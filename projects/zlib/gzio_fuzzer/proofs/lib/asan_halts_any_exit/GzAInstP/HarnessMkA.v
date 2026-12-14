(* SPDX-License-Identifier: MIT *)
(** * GzAInstP.HarnessMkA — the harness's sealed mkstemp at the ASan instance (the musl bridges)

    GzAH/HarnessPreP's [mkstemp_stmtA] (__wrap_mkstemp on the template in the harness's fake frame) at the ASan
    instance (GzAInst/GzEnvA's genvA and gframeA, GzAInst/GzObsA's gnstepA, GzInst/GzSt's gzops), from the strlen,
    memset and strrchr interceptor contracts and lps's openat:
    - [mk_seal]: seal_open's frame, strlen(t), the six 'X's, memset(t + 5, '0', 6), strrchr(t, '/'), and the tail
      call of open (GzAH/MuslSealA's stretches between the interceptor calls);
    - [mk_walk]: musl's open to its openat trap (MuslSealA's openC_walkA), in both configurations;
    - [mk_trap]: [mk_walk], then the forced-only trap, GzAH/MuslBridgeA's trap_openF, taken as the hypothesis [TRAPF]
      so that this file builds in the equivalence stage too (GzAInstP/HarnessMkFO discharges it);
    - [gA_mkstemp_stmtA]: the model's open (g_sys_open's node, its answer, the ghost's new fd) over the two, then open's
      return (MuslSealA's openC_walkB_ok / _err) to the statement's post. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Image SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require D_iface C3_MuslStr D_clx.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzH Require Import GzioNodes GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzInst Require Import GzSt GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import KitA ImplMA GzContractsA WalkA IcptGz I_strrchrL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require Import HarnessProP HarnessTplP HarnessPreP ImplMANode MuslSealA
  TrapK.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require Import GzEnvA GzObsA.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_HarnessMkA () := KReplay.lz_vm "#$}-C99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1A8RT_iface3rtsI4ELinuxProcessSemantics?!s<25State5Model00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C!u7:5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z!sD/!sf23nat00!w7K3Run6config00!x_j9fdfs_only!sw_3Lib5RzCPS:mat_stable!zQkART!tjc3Mem7mem_inv!src6ImageA5asegs!vSdFrame3stkC56Stdlib6ZArith6BinInt1Z2le!sB<3sub!w,j6rt_sp!ymlSTACK_WIN!swj8SEGTOP_A!sva6Shadow4shad!thj:U!ub%TOP!wn=ad!t=k8RT_!t?$!#6L=Z02!#3y15Logic2eq00!ts<6modulo!s~@1C4!sd&5Lists4List2In!#58;4prod!#8I-!sF81!z5krt_frames!swj7fs_size!#4/f8bytes_at!ss_2Gz5GzRel8gz_!sw$!st_4GzAH;HarnessTplP7HW_TPL0!|th3acc!xGlng_clas!xGk4ASTA!#<gJ>Riscv!sE+=machine_state!#<yk8entry_stC!#B%?7Z_to_bv!xflProP:HW_MKSTEMP!uDj?af!}A&_align!#4?73and!v^a!#?`+3cps!#5L9x!wjc7D!#;k%e_open!u#dFrame5wmonoC:!sr]8GzAInstP:!x9&MkA3MkA3AC!#:&<2ltC!#Ef;app!uS`GzH;Gzio!t^&9GZIO_NAME!#8O<list!#IO-!sF81!zTurange!yG9or!~3l7rt_liv!#G3j<!u6,hi!sz_7!yQ&6GzEnvA;!#;-%_pos!#=y'9micromega9SatDivModCZ_mod_nonneg!s,&I!sW5:ZM!s1';!z>%!tn$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!y|=3nat!sEC1!u2N!#PA<!{6%!u~76VarMap1t03!sD@1!sD@2I!sD?!tF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp2!#5$=!ur$1!sF<!#VS&2!t3E!tVF4!uHI5!x8<8B!v^&!sH6!{e-CZ!sT$Checker_soundK!#KK:!|,>bool!#JN>!sF$1!tZA=!tZ0C!{w<4find!#=cb6MState<unsigned_lit!#MZ?3!#=1;>pow_pos!#6V%!#P]<pow!#:X74True!#OI=:pow!#7['!w$::comparison!sp>7!sL%e!}XF5!zcE7!#Fq@;bv_!v}'!#AfvAin_fframe_aclient!#><j!su'!ws73no!t6b5D_kit8agree_on!yF=div!x8=div_mod!sd=mul!sC<=mod!zq$bound!sMAneg!sM25!x{$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#55C!#>:%5!sOK7!{9F3!sJF7!#6wH!#:3E5!~J85False!#<27!uN84!t7>3Pol01!|iw<acc_tpl_keep!{m86eq_!#7,a!tK77TPL_PRE!#S,c9MuslSealA3XS6!tus;tpl0_piec!#Zh`!t&7<!#\_&_mi!}Q=6of_na!#Oz<6length!x&88!x&%_r!w+n9msA_entr!#nPc4Exec3evt!tloMS_RA_LE!#iOke_strl!#VSkmunch!vXdStep8rw_cellsI!thcCells4cell00K!ssn5!sso1!y<n8MS_ENTRY!xCdRzCPS7cps_seq!sti:cps_con!swb1A6I_lift9asta_evt'!tn`GzA6ImplMA;cps_of_ea!{0a1A6D_defs;ASTA_unpack!}mk!#Z#&!#LR73a!#Qt$!#Lm6or!#]dk=!#E4$_stati!#k1j7in!#]Hn9!#H&'!swj@!#H{+shadowK!#Lx<1!#6Sh7outside!#AWv=ACP_munch_low!vBj!#a],wr!uzc3Mem5wr!#tga!#35$kit;!sq$_rw_CB!swbZh_kit9!sw%sub!#@r<to_n!u6a!#8}+8cell!#wnb!su,:!su%!#y\f!tn0wf!sui;!su%!#ybc!sx,7cell_wf!$#269app_nil!#E%`!#Ry&>!#G$'agree!#[P5;ZifyClasses;rew_iff_rev!sQB5mkrel!#G:8!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#{6J<MemImageType7Segment!#wNd3Mem!#KZ+app!#6Nv5TPL1!#kqN3!#;~jcall_o!#?Gj;checked_src!vFw9!vF$_len!t+w8!t+%nz!#\D<op!#Uf,7!zf&9MorphismsNReflexive_partial_app_m!sF&!sa?:respectfu!}X-7Program6Basics4flip!sD=impl!t1?Mtrans_co_eq_inv_impl!tk>?Relation!s6&CPreOrder_Tran!$DV$!vI<;le_preorder!tc?Fr!vQ,roper_proxy!sY?I!sY,!sc0!s\7!u:3B!u:+!wq+!t9?@!tl3!sS?J!sS,eq_dom!tm,!tgE<eq!ta-!#c]<ax!#6X>@!#Xf$_!#>y$_eq!#6aA7!#94%!sMB:!y@,!#8oBeq!sv$!u7;8max_spec!#bkE6!#bDD6!wV?Bsubr!w+&!x,4!#Lg-!u#?AP!zT%instance_!#y5+;setoid_ring>Algebra_syntax8equality!sS86Ncring;eq_not!xt%5!u>+!#q'%6PosDef3Pos3ad!#^I<7pos_sub!te9!t8%_initial4Zops!}D@!vQ/!#4@7!|15!sY1f!sS@5flip2!~;@iff_flip!#4L$!t'-!vi?>!u\$plus_comp!v&G2Z!~'@?eq!#4?0!#Phjcpt_pos!#qdj6ret_!stl8rt_after!svj:rt_pres_ex!#Bgb!#zQ%2MS!#IGc!$Q6$mkR!tbj!wJ$p!#Wr_6Common8PropExec7seg_rom!#oEwACP_of!w_$0!#KxfA!#eK&!#Kx$_nw!#8tA9and!#9E%!wHi;!wH%_even!$&e;!#~c-2!tGc9LiaTuning9zify_don!#Ri_!ws78rw_CB_of!#GrwACP_tran!$Mcd!#gj,msA_scan!szn!#n|%CPY!#5;je_memset!#Ldrd!#7-b!$PR%7acc_sub!#eb;2!$3k9x01!#:r+!#WG$7ListDef6repeat!#MNwACP_weak!t'w;!#4[,!zgteal!szn:!zg%RCHR!{eoE_STR!s{c!v}75SEAL!#~[s!#]U+join3!t,s<seal6_!{4&!t'sname!$$h'!{4v6NAME1!$-3w:!t%%_le!$5j<4lan!$9Cw9!tK&nz!#<F_GzA6IcptGz9e_strrch!#E`a:C3_!|Y$tr<memrchr_resA!$<@w!t/'name_null!#4_rtail!w#c5WalkA!#{F$mono!sv`!#Gt';wmono!#?6$".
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
Lemma acc_keep_shad : forall (m m' : mem) a n, acc asegs m a n ->
  (forall i, 0 <= i < n -> m' (wa (shad (a + i))) = m (wa (shad (a + i)))) -> acc asegs m' a n.
Proof.
  intros m m' a n H E i Hi. destruct (H i Hi) as (b & Hb & Hok). exists b. split; [| exact Hok].
  apply (bytes_at_agree asegs m m' _ _ Hb). intros x Hx. cbn [length] in Hx.
  assert (Ex : x = wa (shad (a + i))).
  { rewrite <- (wa_unsigned_idA x). f_equal. lia. }
  subst x. exact (E i Hi).
Qed.

(** A writable run of bytes as one cell. *)
Lemma rw_CB_of : forall (m : mem) a bs, bytes_at asegs m a bs -> wr_at asegs m a (Z.of_nat (length bs)) ->
  rw_cells asegs m a [CB (length bs) bs].
Proof.
  intros m a bs B W. split; [split; [split; [reflexivity | exact I] |] |].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact W.
Qed.

(** Three pieces of a byte run. *)
Lemma bytes_at_mid : forall (m : mem) a l1 l2 l3, bytes_at asegs m a (l1 ++ l2 ++ l3) ->
  bytes_at asegs m a l1 /\ bytes_at asegs m (a + Z.of_nat (length l1)) l2
  /\ bytes_at asegs m (a + Z.of_nat (length l1) + Z.of_nat (length l2)) l3.
Proof.
  intros m a l1 l2 l3 H. apply bytes_at_app in H as [H1 H23]. apply bytes_at_app in H23 as [H2 H3].
  exact (conj H1 (conj H2 H3)).
Qed.

Lemma bytes_at_join3 : forall (m : mem) a l1 l2 l3, bytes_at asegs m a l1 ->
  bytes_at asegs m (a + Z.of_nat (length l1)) l2 ->
  bytes_at asegs m (a + Z.of_nat (length l1) + Z.of_nat (length l2)) l3 -> bytes_at asegs m a (l1 ++ l2 ++ l3).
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

Lemma pc_bdeec : (Z_to_bv 64 0xbfe24 + Z_to_bv 64 4)%bv = Z_to_bv 64 0xbfe28.
Proof. apply lit_add_lit. Qed.

(** openat's answer, decoded (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzBridgesF's, on the ASan side). *)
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
  implMA asegs node gnstepA obsF (k s) s Q c -> implMA asegs node gnstepA obsF (mbind mget k) s Q c.
Proof. intros B k s Q c H. exact H. Qed.

Lemma updA : forall (f : GSt -> GSt) s (Q : unit -> GSt -> config -> Prop) c,
  Q tt (f s) c -> implMA asegs node gnstepA obsF (mupd f) s Q c.
Proof. intros f s Q c H. eapply implMA_upd. all: first [intros ?; split; reflexivity | exact H]. Qed.

Lemma unrA : forall {A} s (Q : A -> GSt -> config -> Prop) c, implMA asegs node gnstepA obsF munr s Q c.
Proof. intros A s Q c. apply implMA_unr. Qed.

Lemma retF : forall {A} (a : A) (s : GSt) (Q : A -> GSt -> config -> Prop) c,
  Q a s c -> implMA asegs node gnstepA obsF (mret a) s Q c.
Proof. intros A a s Q c H. eapply implMA_ret. all: first [intros ?; split; reflexivity | exact H]. Qed.

Lemma bindA : forall {A B} (x : @M GSt A) (f : A -> @M GSt B) s (Q : B -> GSt -> config -> Prop) c,
  implMA asegs node gnstepA obsF x s (fun a s' c' => implMA asegs node gnstepA obsF (f a) s' Q c') c ->
  implMA asegs node gnstepA obsF (mbind x f) s Q c.
Proof. intros A B x f s Q c H. eapply implMA_bindK. all: first [exact gA_nstep_obs | exact H]. Qed.

Lemma sysA : forall {B} (n : node) (dec : resp -> option Z) (k : Z -> @M GSt B) s (Q : B -> GSt -> config -> Prop) c
    (P' : config -> Prop),
  cps asegs (eq c) P' ->
  (forall c', P' c' -> exists rsp mo1, gnstepA n (cfg_model c) rsp mo1 [] /\ obsF mo1 (cfg_model c')
                       /\ forall a, dec rsp = Some a -> implMA asegs node gnstepA obsF (k a) s Q c') ->
  implMA asegs node gnstepA obsF (mbind (msys n dec) k) s Q c.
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
Lemma acc_tpl_keep : forall (Σ : rts RT) (m m' : mem) sp P f k T n, acc asegs m T n -> ACP Σ sp P m m' ->
  In (f, k) (rt_frames RT Σ) -> f mod 64 = 0 -> f <= T -> T + n <= f + fs_size k -> 0 <= n ->
  (forall i, 0 <= i < n -> ~ P (shad (T + i))) -> 0 <= T -> T + n < 2 ^ 47 -> acc asegs m' T n.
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
  fdfs_only PM -> mat_stable PM -> ART RT Σ m -> mem_inv asegs m ->
  stk asegs m lo usp -> rt_sp0 RT Σ - STACK_WIN <= lo -> SEGTOP_A <= lo -> shad USTACK_TOP <= lo ->
  lo + RT_STACK + 128 <= usp -> usp + 16 <= USTACK_TOP -> usp mod 16 = 0 ->
  In (fT, kT) (rt_frames RT Σ) -> fT <= T -> T + 16 <= fT + fs_size kT - 8 -> T mod 8 = 0 ->
  bytes_at asegs m T (gz_bytes HW_TPL0) -> acc asegs m T 12 -> rng_class RT Σ T 12 ->
  ASTA RT Σ PM (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz T) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                         s11 t3 t4 t5 t6 F fc HW_MKSTEMP m)) cf ->
  cps asegs (eq cf) (ASTA RT Σ PM (fun ms => exists (m4 : mem) (t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
                                                  (F' : bvmap 5 word),
      ms = entry_st ra (wz usp) gp tp t0' t1' t2' s0 s1 (wz T) (wz 577) (wz 384) a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7
             s8 s9 s10 s11 t3' t4' t5' t6' F' fc D_iface.e_open m4
      /\ ART RT Σ m4 /\ mem_inv asegs m4 /\ wmono asegs m m4 /\ stk asegs m4 lo usp
      /\ ACP Σ usp (fun x => T + 5 <= x < T + 11) m m4
      /\ bytes_at asegs m4 T (gz_bytes (GZIO_NAME ++ [0])))).
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessMkA ()) [] "#De5p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3p'4p'5p'6g0000p,2RTO1g001;p-0pB1000g0021S1!s-$TS11g0032S12Q!s%1g003WS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%vg004<Q!tn$4hS1;!te$!t]&<O1Q1:O2S1=Q10Q11Q17O1!s;$g005M!s;'!u$$>O1S1?O1!uu%S1@g005oS1AQ!s%'g006MS1Bg006lS1Cg007afV!vX$92fW!s/$:CS1D!vp$fYf8O3g00;NS1Eg00<ZS1Ff9O2S1Gg00=gS1HQ1Ff:f9f8O4g00?1S1Ig00?MS1Jg00?jS1K!ss%\O2g00A8S1LO2f:O2Q!sP$BIS1Mf;!s5'CYS1Ng00DcS1OO1f<!s?'F5S1PQ1Pf=g00FRS1Q!sv$GbS1R!vQ$!wm$SO1S1TO2!s^&!sV$Q1RQ!x=%UO2Q1O!s^$H@S1V!v1%HZS1Wf>Q1U!s@$I:S1X!um$IXS1Yg00IoS1Z!v`$BO2S1[g00JOS1\!s9%f=f<!ur$JoS1]!ub%bO2O3Q1If>f?!tW+@!t0$Q1JQ1Pf?g00L@S1^f>O1O2!tr$!x4$_O2O2Q!tj$Q1WfAQ1_O2Q!t`&MOS1`Q1FfEfBg00N\S1ag00OjS1bO1!tT$Q?S1cQ1FfFfCQ!v9&2Q1;!yj+dO1S1eO1S1f!sW$RHS1g!u,%hfDQ!s<&SYS1h!s<%ifhQ1Vg00TeS1ig00UlS1jfgg00W<S1kQ19fFO2fffefdfcfbfaf`Q!s>%EO2f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIg00WbfHOSO2fBO5g00Y:!tU$p,2AFfjfIfEfDf@f7O8g00ZQS1l!vL,E!uh$!xx$m!vT&!wC$MfE!vu%!sR-FQ!sJ3F!xn$ZlS1nQ1F!sP$CfEO2Q!v$'lfkQ!ux$\6S1oQ1@!s%$o!~%'!s/~!s/-=!s%$!u?%if>Q1jfy!w4&XO2fxfwf<f;f:fsfr!s>&WO2!s0%!v=$;!#5X1!s8$4O1S1pO1S1qO1!s$-2S1r!sb-!s_2!y]$sO1S1t!sX/uf9f8f7f6f5fjfifhfg!y404f3f2f1f0f[g00\PS1vf=OSO3!uN$!#4'%{f=!s7&EQ1Ff=O2S1wQ1lg00]]S1xQ1FfZ!sJ+H!sJ$fYfXO4!sK%^iS1yf{fX!x^$l!};&X!u=$<O1S1zO2f0!xa$`AS1{f0!sF,;!sI&|O1S1}O2O2O2i201xpB0120!tF$5Q!}A%=fWQ!}<$`]S1~!#3Y$a:g00bPS20!tK$Xg00c0S21Q1AO1O3O3O1S22O4!t$%!t-'12F'!t/$1O2i223t6!s5%!sC$33t5!s5%3O2i243t4!s5%4O2i253t3!s5%5O2i263a7!s5%6O2i273a!sq&7O2i283a!sq&8O2i293a!sq&9O2i2:3a!sq&:O2i2;3t2!s5%;O2i2<3t1!s5%<O2i2=3t0!s5%=O2i2>2m4!s4$>O2i2?2ms!s4$?O4O3f0!}2,H!}24I!wO$cP!~J-ofNfJ!~N$<O8!x0${Q1XfJ!}~&!x=$JQ1^fI!z4$23Q1JQ!#9d&oO2Q1L!~S&g00dgS24Q1IQ23!{/7!s%/S!{g/S25!s/'6O1S27!#7u%MfJ!t'%!#<I$YQ!#8p%AO2S28Q!#8k%Af1f0O4S29g00eAS2!#4z$fqO2O3Q!t_%1PfMQ1^fLO1O2f2!#8}'2f!uL$;fMO2O2!#=k$i2@1npB112@i2A1p!s1$A!yV%!v@,K!v@/KQ1^fJ!v@%<!v@/p!v@/!tZ&2<Q!uX-K!uX128Q29Q!u9'r!u91NQ1^fM!t5%=!u<'2;fN!u3,!u-%!u%,Q!#6e-!xD$!#6e%qfpQ1iQ!#6`~!#6`R~!#6H%]O2f}f|!#6`%xfw!s>&\O2Q1rQ!#5P/ofnfmflfk!#5Z,!#5P+`Q!#5K5p+01A!#5&'w!s+$xQ1Ff_!#5?2^f]O4!s7$y!s[%]!#5=/]Q!#55&Q!#50&]Q!#4x&!#4s%_!#4s/\Q!#4?2!#49&!#42&!#4'&!#3|&!#3u&!#3n&!#3g&!#3`&!#3Y&!#3R&!#3K&!#3D&!#3=&!#37&!#310!{0$M!{0+2=!zz/s!zz7=!zz/N!zz?u!zz1QQ1^fP!zz%>!zz-Q!zz?!w0'OQ1^fN!sc%?!tr/t!tr7?!tr/O!tr?v!tr1RQ1^fQ!t5%@!tr-R!tr;!|l0NO2S2A!|o+uft!|o~!|oWp+01C!|Z&aO2p+01B!{>%!|x%|f{!sD&`!|x6sfrfqfp!}$0!|x,d!|x;E!|x7c!|x3bfa!|x/Efa!|x0a!|x$S2B!|{0a!|{$S2C!|~-c!|~0`!|~~!|~WIQ2>!z}/v!z}7@!z}/R!z}?y!z}1UQ1^fT!z}%D!z}-U!z}=l!sd,SQ1^fRO1O2!tN/S!tN?z!tN1VQ1^fU!#<P-2;fV!tK9!|H0RO!#:6+yfx!|E~!|E[G!|#&e!|E%F!zc%!|E$!|P$p+01@!sJ&d!|K6wfvfuft!|S0!|K,h!|K;I!|K7g!|K3ffe!|K/Ife!|K0e!#:E4e!#:E2g!|E0d!|E~!|EV!{~&D!zV/U!zV?}!zV1YQ1^fX!zV2Y!zV9g00f!#GF-|f[fWfVfRfIO8!sy,WQ1^fV!#VS'2!s%F;!s%'!s2/!s%D!#VN$2EO1S2F!s2%G!s,%H!#Gh-O1S2I!s71!s$7S2J!v`&!u'J!u45!s%I!#IG&!s$]S2KfWO2O2g00gdfWO1!u-$mQ1^fWO1!s>$i;S2LfZ!#Z\%IQ1XfZ!s0'!s;$S2M!s4'Wf\!s9$!xc-000Q2Lf\!#[y%!sf$\!sf,UO2S2N!sf,^!s9$!sf5[!#M~%!sf$[O2S2O!s['mO2S2P!si,]!s9$!si21A!s%020g00ilS2Qg00jXS2Rg00kDS2S!#RU$kmS2T!s1%lVS2UQ!s%'g00m5S2V!v\%WO1S2XO1S2YO2S2ZQ!sf$Q!sa$Q2WO2S2[!s:1UQ!sb$2S2\!s9'VO2S2]O3S2^O3S2_O3g00mTS2`O2Q21Q2QO1!s:$n@S2a!s5$g00n`S2b!sf$b!tv%o>S2cQ1AO1f2!s;,\S2dQ1Af4O2S2ef5Q!sJ&O4S2fO4f1!sQ%!s='f3!s6'!s\$5O2S2g!s\1hO4O4g010:S2i!s<$g010XS2jg011<S2k!s;'1gS2lg012FS2mQ2mg012fS2ng013FS2oQ!sQ&Q2lQ!sG$Q!sB%jS2p!u5$14US2q!wy$!xS$rg0158S2sg015_S2t!sA$|O2S2u!tb$6BS2vO7g016bS2wQ2mO1Q2j!t77Q!tN9Q!tI'7DS2x!v$$!t4%2!#Y?$2yO2S2zQ2uO3S2{Q!tZ$7gS2|!sR-!#3Y%2S2}Q!u6&!~i:26!}G3~O1S30O2S31O3S32O4Q2vO7Q!uD^!tR'XO2S33g018JS34Q2z!t&h!vC/3O2S35!t>'UO2S36O3S37Q2sQ!vA&{!sE'_O2S38O3!tTg32!t0$!wq+!wE%39!t&4!sk@!tu$!s[+S3:O8!s$'g0191!sb,nO2S3;g019SS3<f0f2g01:ES3=g01:_S3>g01;?S3?O2S3@Q1VQ!s9%_f0f2O2Q3?O3dg01<K!wa%f!x\$AO4S3Bi2B4__ffpB212Bi2C8__varmap!s8$Ci2D5__wit!s5$Di2E4__x1pB012Ei2F4__x!#=s$Fi2G4__x3!s4$Gi2H4__x!#]o$Hi2I4__x5!s4$IQ!#5x11IQ1mf4O2S3C!#<~%4!~n$3DQ1Jf3Q!zc%EO2!#R@%!sB$F!sQ&3!xl&G!#m;%6f7O2S3H!xd&I!#7q%Jf6!sn&Jf5!s:&Pf5!sc&Kf6!#7l0!s+812E!s+$F!s+$G!s+$H!s+$If0Q1^f\O1f]!#J+&p+01CO2f`f^f4f;f?fMfUO:i2J7__arith!vs$Ji2K7__sat17!s7$Ki2L!s7&8!s7$Li2M!s7&9!s7$!#;K$PfZ!u4$f\O2S3LeQ3Lg01<jQ1Pf\g01>>S3MQ17O1S3NO2S3O!#:|%_O2Q2OQ!#<:-]!#<:9]!#<:-]O2Q!#</-_!#</5g01>\S3P!#45&!#@~$3Q!#6U$3R!x0%Q3QO2S3SQ2P!s7%g01?DS3TQ!sP+U!s~'S3V!s/'W!tJ&!sd%!s[$aS3Yg01@=S3Z!sc%f1O3pB0000i2N2Ha!z2$NS3[Q3XQ3Y!si'U!#D\/NS3\Q2Lf^!#>:-^O2S3]Q!#>/-`!#>/5f2Q!}B$@aS3^g01AGS3_!tu'O2S3`Q3SeS3aO1S3bQ3V!{`,20Q2QQ2RQ2_Q!#<r0S3cQ!#<p%Q!#<k,!#<'-dQ1Af3O2S3d!#<L$!s7$!t@$eO4Q!#;x%!#7l^!#E'O;!s/-sO1!s$GS3fO2S3g!#6O,dO2S3h!#5m'i!#7Q`!#8[$!uCV!s%@2~!uQE!s$3S3jO2S3k!uP+l!#;Qf!s+%!#>8&27O2S3mO3!ui'TO2S3nO3S3oQ2sQ35!#;Fg!wu%}!u@+p!su'g01AhS3q!szV3!sz$!uE$!#=k'!#4c$rO3S3s!u/+!sl@sQ34g01BLS3t!{,,!#34$uQ19O3S3v!sq&O7!#<^&Q3;Q3B!#;H$!#;<$!#;3$!#;'$!#:{$!#:s$Q!#:Q-3f!#n6,1!#9>%wQ3j!s;'!#:;$!#RB$!wP$x!sW'3f!#;4$y!#U'&XQ1Pf4!uh&z!#;-$3zQ3!#6]3!#:/@f0fafdfcfGfUfVfXO!#9G$J!#9'$!#9S$!#9H$!s8%i2O!#9N$20!s7$Oi2P!s7&1!s7$P!to,3O!te&O!te&eO!$&P%g01BoS3{Q19!#{;%3!#e{$3OO3!vK$lQ1If]!#jw2!sl$O2S3|g01CYS3}p+01Cf_f]f\f1fO!#77%_O2Q3]!#:M/`!#:M9`!#:M-`!#:M1b!#OV9_!#8B-_O2!#8?/a!#OHB!#7i+!#N:1YO1S3~O2S40!sB'[Q2]O3O3!#8:%!s`:3~O1S41O2S42Q2^!sU+!#8i&O3S43!#8k13ef!#8v84Q2eO4f3!#Mm+!#8iD!}xW!#KU+dO!u1$4!#F_/!}oB9Q34!~]&44Q36O3S4!#4[&!#JSbr!#4]/!#5Q`3Q34!#6E+S46!su`45!#Kr,!#5R'}O3Q38O3S47!u&h!t3$44!sr3!#7MW5!#K|048!xFG!u>+!#6q+!#6sN!#J`$Q!}&/!#3W$3f!z#$9Q1{f1Q3GO!#75&mf3!#JI'2O2S4:!#7L%6!#7L$4;!#JI%3!#J$$!$8L%If4f7O!#tT%f5f6O2S4<Q1{f6!sV&5!sF%!sV$!#JMZf0fbQ1^f`O1f5faf4f8fCfQfRO!#IR$Ji2Q!#7&$33!s7$Qi2R!s7&4!s7$Ri2S!s7&5!s7$SO7i2T2H!$07$T!s+$0!wF$|g01E?S4=!#dy&!#KZ%Q!$;z%!#Ki&_f1O4!u--0!#ks&A!$C`'!#r$+f0f2f1O5S4>!wV'Ifc!wS%?Q1If1Q1Pfd!#6l%S4@!wy,4!#8R'f3O2O2g01FNS4Af7f1O1!$A|&!tQ%S4BQ1:!wT'Q3{Q19f0O2S4!u7${Q4Cf4O2O2f7f1f;!sG&!tT$DQ2Lfh!#Og$4E!#8$%hO2!#9:/j!#9:5S4FQ2Lfj!y>&G!sa&j!#9@1l!#9@5S4HQ2Lfi!#L,$4I!sa&i!#9F1k!sF&J!sd3K!{H1!#9O3!#9<+Z!#9<>42!#9E0XO2S4L!sX$S4M!#9B5!#K+8!#9:/5Q3dO4!#`y&Q2h!#`4-!#`g-!s+%f!sE/!#`_/4NO4S4O!#9v~Q15!#9v$P!#9vT!si%qO2S4Q!#9sh4Q!tT$!#7onP!#:gl!ug&eO2S4R!#7z'S!uhaR!#K0/S4T!#9hB!#9;H3!#9;f!#\m9lQ!#9;%!#3V$!#3v%w!s0%2f5O2Q3FQ1If6f4O2S4U!sY$!#8h%3K!#8Z\!#\%&f9f:fk!#4p%5O2S4Vflf4f7f8fMf\O:!#8h$!#8]$!#8R$!#8G%2f2Q4DQ4EQ4FQ4GQ4HQ4IQ!#3S-!~I&!#D^63dO4S4W!}EZ!w~I!#BW'O7S4X!xz+4X!#N6YlQ1If0!#85$Y!w{%2!w{%!s@$!s4$S4ZQ1{f2!#9Z$!wI;f0f9Q4Vf:f4O4!w#=O3!#<D-g01FgS4[!tZ,5!#:q+!yT$!sN%f8f7O3S4\ei2U2HP!s<$Ui2V2Hb!s2$V!s+$Ni2W1!s7%Wi2X1!#]C$Xi2Y1K!s1$Yi2Z1!sd%Zi2[2mB!s2$[i2\2mA!s2$\!#=B5!#=0'4?Q4@Q4BQ4\!zU:W!s+$X!s8-Z!s+$[!s+$\!u_+Q1X!#<l$]!#O&%f!#=t$^!#|3+_Q1^f^!$,H$!#z6%2Kf_O2Q4!sk'2BQ1Pg01H4S4_Q1Pfa!#Rr$_O2!#zbV!#{jG4`O2S4a!#>s%aQ!$2~$O1f7!u-&`Q1^f_!u-+g01HQS4bQ1Pfb!#Dy$_O2S4c!u=$!#`L$_Q1XO3S4dO1S4e!s<'Pfc!#3$$f!u\%I2S4gQ1_Q4_Q4f!#E?'W!s3,O3!#>>&hg01IOS4i!sC'S4j!#d[%!s4%k!#V',WQ1Pfd!#31$l!sF&m!uW&m!#@f/S4ng01J6S4oQ!sQ+p!t#$!u:$2S4q!t#$!s7%!t#$e!#Fy$r!sT&s!x9%4s!sV$!t#,tg01J]S4uQ!sQ+vQ4d!v'&!xM%ff7O2S4w!xP&X!uf,xg01KCS4yQ!sD&S4z!sd,!tW%gf8O2S4{!sd%4{!sd,|!vq$!s?%S4}!sY,hf9!ww+~!tV$bfh!#BR$50!x/-m!x/%51O1S5!#Wo%fiQ1PQ4gQ1mQ4_!#CQ%!ww$!s2+!tP+53Q4i!#Ct&54!wp'!s4$5!wp/fj!s<&6!wf%56!#VP/S57Q4o!sK+8!so$!tk$2S59!w`'mQ4!|_&4J!wL15:Q4u!#E+&5;Q51!wF+fl!#X#%!w<,5<Q4y!s>&S5=!sT,1Wfm!s<$fm!sS,>Q4_!s=&S5?!sM&n!s6&@!v{&p!w3%5AQ!{n'fq!ve'_Q4_fq!{^,!s2+!t2,BQ4i!s=&S5CQ!{L1f!yn&5D!vZ&D!{B15EQ4o!sK+FQ!{11fs!s?&G!vY%5G!vY2HQ4u!sK+I!zy/ft!zo45JQ4y!s>&S5K!zi/fu!s<$fu!sS,LQ4_!s=&S5M!sM&v!s6&N!vY&x!#K,$5O!zV-U!zV&PO1S5Q!vo&y!vo'UQ4_fy!#KD%Q1W!s2+!tH,RQ4i!s=&S5S!zV'!s4$T!vz0z!s<&U!vz&U!#LC/S5VQ4o!sK+W!so$U!zV&X!w,'UQ1Wf{!sJ&Y!w,&Y!w,2ZQ4u!sK+[Q5P!w,,|!#`>%!w,-\Q4y!s>&S5]!sT,1Wf}!s<$f}!sS,^Q4_!s=&S5_!sM&~!s6&`Q1Af5Q3=Q3^Q!#qH$!vW&5TeS5aO1S5bQ1lQ!#:q'!#Qg$5cf=!s\1!z~%4keS5dO1S5e!#;Y+8!v\$f8!sK&S5ffE!sc1!#3J$55eO1S5g!s`,@!s`%@!sH&S5hfMQ!t-%i!sL,HO2S5jQ1{fH!t1+kp-0!s%%!uh$!#PEL!s8%L!s/%g01KiS5l!s1%LRS5m!si$RQ2EO1O2S5nQ2[O3!s]&!sO$Q5nQ2\O3!s4'!sX%_O2!#QI%O3O3S5o!#QT,!#Pw&!#PuE6!#Eg$5p!#Px+!s+%dQ1Af6O2S5qf6!#P],5r!s5/!#Q?4!s+%g!sZ1sf6!#dA$6!#dAdg01M;S5t!sB7f8O6S5u!#P-C34Q38!#P|Lj!tV;_S5v!#OoU8g01NCS5wQ3!$/D&O6S5x!tW,!#S|?!#c<&4PO3Q5w!s7%g01NjS5y!t/%Q39O3Q4Q!$0L'O8S5z!u_C!#sL\!#S$+!w_:9O6S5{!$3Rg4RQ44O3S5|!#y_+2JO!$5`g!$48-5|Q!$4,,S5}!t$+!xc:!v]:!v0::O6S5~!xYH9!u\&4`O2O3S60!#l$+!$6L+}O2S61O3S62!#Td+6!#Tfbi2]4__x6!s4$]i2^4__p!$3Q$^i2_4__p!#N<$_i2`4__p!#Nx$`!#6+>1lf6Q1{f5!#83'dg01OMS6!#9Z&64!#IT+2f6O2!#@k'f3O2S65f7!#<m+!#7^+6O2S66!#Ec$!$30$!sb$!$H>'Pf4!#:E$67Q!$3j$lf=Q1{Q1Pf6!v|$S68!s^$!$NY'Q!tb'!s+D!#Vk=!s+$]!s+$^!s+$_!s+$`!$W4$1Pp+01DQ1z!u^$fK!tX&!u=${fTQ1f!u6&XfJO2fJfTQ1^p+01BO1!#wd$K!sh$f1fPfSfQfrO>!#Sb$i2a2H!#y]$ai2b2H!#i2$bi2c3H1!s?%ci2d3H1!s@%di2e2r2!s2$ei2f2q!s2%fi2g3H!$51%gi2h3H!$5O%hi2i3H16!s3$i!sk'j3H1!#U6$ji2k2r!#zx$ki2l2q!s2%li2m3H1!#k5$mi2n3H1!t:%ni2o3H1!sM%o!tr'p2H!#kr$pi2q2r!u2%qi2r2q!s2%ri2s2H!tp%si2t2H!to%ti2u2H!tn%u!s+$bi2v2H!tm%vi2w1r!s1$wi2x1q!s1$xi2y2H!tj%yi2z2H!ti%zi2{2H!th%{!s+$ai2|1H!s1$|i2}2F!|F%}f0!$MB$2Kf`O2Q4cQ4hQ4jQ4nQ4pQ4tQ4vQ4xQ4zQ4|Q!#Mb$!#MQ$50Q53Q54Q57Q58Q5:Q5;Q5<Q5=Q5>Q!#J0$!#I~$5AQ5BQ5CQ5EQ5FQ5HQ5IQ5JQ5KQ5LQ!#G#$!#Fu$5OQ5RQ5SQ5VQ5WQ5ZQ5[Q5\Q5]Q5^Q!#CJ$5`!s+$bQ5cQ5eQ5fQ5gQ5hQ5iQ!#A2=!#A/9g01OjS6:!s1%P!sB$3M!$BU&6;Q2ZO3S6<Q!#@E@!#i+x!#:P%Q!#:PA7O6!#9CD!#<B[!#@3CPQ34!#8%&fO2S6=!#j<h!#;v%KO2!u|$R!#;|I!#gy,!#;DP!#@YH!u_&zO2S6>O3S6?Q2sQ60!wj+{!#:kf!#:U$!#:M$!#:EB!#9J&4O!#h[$!#:105!#:1$65f6!#:#/f8!#:w%f!#P;$!~_$5O2Q!#i6$!#:4%!#89$68!%6|%!#9Yk!#9S3{Q69!#9V+}!tb'1XfT!#9S$J!#SK$JfT!#9?7sO=!vv$!#e{$a!#6<$!s+$c!s+$d!s+$e!s+$!$KU$g!s+$!$GK$i!sJ-j!s+$k!s+$l!s+$m!s+$n!s+$o!sz-!$L3$!#7-$!#7?$s!s+$!$L<$!#7h%!s+$v!s+$w!s+$x!s+$y!s+$z!s+$!#7F%!s+$|!#7;+n21110000102!s/$!s'$!#d[+!#by$zO2Q1N!s3$f1O2O1S6!#PI$Q6@!sI&!#>_%O1S6Aei2~2Hi!t4$~i301!s1$3!yl$4^Q6A!x1,30!#}z8Ffbf0fdf1O5S6B!s_&4Af3!tV&d!tV%O!#}G/30S6Cg01Q4p+01Hfff3fdf2fbfafcQ1ffOf1fTfIfSQ2Lfc!#XY$6D!xr&c!#}31e!#[//!s+%S6EQ2Lfe!#An%!$N~$Xfe!#}31g!#Wn/!sa'GQ2Lfd!#]R$6H!sa&d!#}31f!#`%/!sa'!#s7,!#p[2!#pKD!#IYK!#H-+}O3S6J!#Ig/6K!#NNQ6=O3S6LQ2sQ6J!#N6'!$@8Y1P!#Xk%S6M!$/0%1!#k}'O2S6!wD%Pf1!#8n%O!#4H$!#q5AQ1^feO1fffgfV!#q9<Q6DQ6EQ6FQ6GQ6HQ6I!#u&4!#Tw$!wR,!#<bD!#:b'!v2;!y+'fO2f0!tj;f0!tl6!vV%!$N>4!#X5%!s632!#w9+2!#WO,6P!#W>F!u`C34Q2u!y\+Q!#=E`uQ!$I{8!w4E!#~N+6R!#;zJ!z>'{Q1Xf1O!#|{%1!#9,'!z8$S!#:5:f0!yn$HfW!ypD3PQ3Q!%?$&;Q1|O1O1S6TO1S6!{[$VQ3S!x}&6!#d\%1XQ!$Vk$!sH%W!#ct'6!#vH%S6Y!$V-%!$VV$6U!$VV+!uV$NS6Z!$VP/!sk,!u8$NS6[Q2L!#4}%!uj&g!#5B1i!#5B5Q2L!#4w%!s[&f!#5<1h!#5<5f3Q3aO1S6\Q6XQ!#?g2A!$3+<!#b4-_!#a7$!$W026]!#a375r!{V/!{},ef3Q2gO4O4S6^!$W+`!$fn,2EO2S6_!$-r&5O2S6`O3S6a!#7%+39Q3!u#$b!zl+c!#Za`gQ2sQ6_!su+d!#[Xk6a!#8o0e!#]de!v:&<O2S6fQ36O!}r%!$Vr'6g!u5ao!v+$f!su+h!su`6bQ!$VF/6i!#4@H6LQ34Q!$U7$3uQ11Q6T!zf%j!#;o'!#ITg!%=s$!s%2IQ!$hc$1Q30!#<'$k!s;$ff!zQ$!#C~&2!~T%3IO2S6mQ1IQ4;Q3jO2S6n!sI%!#[o$!$Ut'f7O2S6o!sr$J!s3%p!#\='!#=+$q!#3i0!s+A!#\1C!#=V$hO1fifkfl!$i'-OO2fjfGfOfYf]f^faO<!#7%$i31!$EO%6pB2131!#7:4!s>%i32!sO&7!s7$!#6r$Pfc!#\o$6WO2eOC!w+$U!s+$Y!s+$Zi332m'pB0133!#FZ26BQ6CQ!%Y]$3!sp%4!uk4ZpB1133g01RUS6rQ2aQ1?O1S6sQ1aQ1bO1Q6s!%/>%dfaf0O4i341l!tA$4fMQ1~Q1?Q1ag01S1S6tO1!s9%g01TIS6uQ20!sG$kQ1>!#vL$6vQ21!t4&wO3S6xO3O3S6yg01UXS6zO6!t?&cf`Q6yO4g01W4fdfaQ1aQ!t1$6uQ6xf0O6Q1l!tl,!sE'!%2'%!s=%Q1Pfag01XQS6{g01Y1S6|!u&%!sS%2O1S6}O2S6~Q6uO4!s_-Q6~Q6{Q!sV%6u!sQ$70O2Q6x!%2=$!t6,efb!tM7eQ1PfbQ!t-$71!t-/eQ1PQ71Q!sv-!%7z/`O2S7!%7}'p+01Hp!%6G$!%8'~!%8'WU!%7_%sO2S73p+01!t~$S!%8-+Op+01N!sM&rO2S74!%812p!%8e'p+01Dp+01Cp!%B@'p+01@f~f}f|!%8F,v!%8F:W!%8F6u!%8F2tfs!%8F-WfsQ1!#QB,s!%8F4s!%8F2u!%8F/r!%Ae~!%AeU!te$gfd!zX7hQ1Pfe!zX&5!zX/h!zX$5!zX1!s]'iQ1Pff!s]&6!s]/i!s]$6!s],!{50dO2S77!{5/Lp+01K!{5~!{5[Y!zf&w!%@:$X!y2%!{2+Sp+01R!sJ&vO2S78!{27Jp+01Ip!}n+p!{F@!{;-z!{;;[!{;7y!{;3xfw!{;/[fw!{;0w!{;5w!{;3y!{;0v!{;~!{;\kQ1Pfh!zE$!zB/l!#>g%i!s@%!zI+g01YQS79Q6sQ6y!#:q+nfkf0O4p!#:l$9!#;:+!#9{+mfj!s='!sn%oflfmfkp+01Np+01Mp!{3+!xfUp!#5-,{fzfyfx!%Fj7cfaQ2Lfk!#\5$7!$`/$Xfk!#\51m!#\567;Q2Lfm!#Wx$7<!sa&m!#Mq1o!#\567=Q2L!$;^'!s^$l!#Mt-5@!sW1!#C|%!$MZ=!#UG+7>!#L[f!#[G&3mO3S7?Q3n!#I<%!$eK'7@!#\:Q!${F+7O1S7AO2S7B!s|2!#GOHS7C!#G-+!zX%0!#FA,1O2S7!#Yo$Pf1Q7A!%H/$!#Ej4S7Ef0fpfqfcO!#up$!#U46!sn%m!sn%lO2eQ7:Q7;Q7<Q7=Q3RQ3WQ3[Q!%'?$!$?}%7!#b4&n!#S;1p!#aQ67GQ!%&o'!xR4dQ1A!uI%H!#sACl!#YCI5Q34Q!$yy+!w;BS7!#\{$IQ6M!#J[$7JQ!$ic$!%-<0ES7Kf0fsfeO2!vm-Sp!#Hm9p!#Hb&fl!sq$!vx'!#Y@'2GO1S7LO2S7M!#Y3+7L!#Y31!sH%N!tZ'S7O!s/'P!#Y3/7L!#Y337Q!#Y3/!sk,!#Y3%7RQ2L!}{&!xA&o!~@2q!#Y367FQ7GQ6\Q7OQ1!#XUB!$vq'41O1S7SO2S7T!#yv,!$wSE7SO1S7UO2S7V!#YS?^O3S7WO3O3S7X!$wz67Y!z:+!#Y-D!#X#D!#WRD!#Vra6_!#aP07Z!t?D!#V~C!#VQD!%,D+!sj<!#VF+!$]P:6!}]H!#V`,2GO1O3S7[!}p'!#Vb/!#Vfu6kQ6lQ6mQ1If7f3O2S7\!#5g%7!#VY%!~n$]!#70+7!#70,8O2S7^Q!#W?$!s3$_!sO$Jf8Q30O2f9O2S7`Q1!%tl&!sJ$a!$FH$7N!|d3!s+J!#VrIpO1fqfsft!#Vr-WO2frfOfWfafbfefffhfi!$3B&p!#Vk?!#4|&!uB'k!#D:$k!u?&efdOYg01[DS7bQ1F!#Hp26sQ6s!#G\+2Q1j!#G3$g01\MS7cO2S7d!&&m&Pfo!%0u$7!%a1%Pp!#Ov'p!#At'!#Gt%nO2S7f!sa'XO2S7gQ7fQ7g!#B-ig01]bS7hf1!#H-%g01_2S7iQ20Q!%{X,Q1Jfo!#<7$oO4Q21Q28O1S7jO3fqf1!#H@%xQ1F!s5-EQ1F!#;G$k!t$%`>S7l!s;$Q7eQ20g01aLS7mg01bYS7nQ7Uf0O2S7oQ20Q!s>$cfS7pp+01JO1!s;%Q!s6%K!s62QO1Q21Q7m!&'1%3O3O4!#I{%1fpQ7e!#I&-i354junkpB013!#Hh%33O2i363ms!#\/$6!#Lm%!#TU&l!wv%!#F]A!sS&k!%fV-p!#FgZg01e3S7qfn!we%i!yz%!tg&PQ7fp!yS6p!tj1!t`&m!t`%!#HSgQ7qfpOSS7rf0O3S7sQ6r!tf,Q!t@&o!{G>p!tr+!u;&!#J@jQ7qfqOSQ1iQ!}dL!}T/s!}T&t!u3%!#ZW$p+01Rp+01Qp!w>%4Q7g!s+%p!#L[tQ!}F-Q!}A8s!}A%sO4Q!}9$u!}91!s5+!}/$Q!}&+t!|@'o!|I0N!|Y2O!s62U!|i@tQ7t!|i/!|a3!|Z%S7uf0O!$Gw$?!#U/$O!$HW$!$/6$?!ww$s!wzYr!wz&v!wz%!wu3!uJ$!zR&qO2S7w!x+$w!x+&!#Q\n!x%Er!x%%r!x%'t!x%1t!x%:v!x%9M!wq2!x93T!x%@sQ7v!x%Gx!#HL$!#=<'?g01fGS7y!#]e+jO2S7z!#]e-!wG%!x9Sq!x9&{!x9%!x43p!#76,pO2S7|!x9$|!x9&!#Vjk!x6Eq!x6%q!x6's!x61s!x6:{!x69L!w~2!xF3S!x6@rQ7{!x6G}O4S7~!wkE1!#bR~!#bRH_!xS&}!xv%^p+01]!#bR+Yp+01X!sJ&|O2S80!#bR6!#9qAp!yD1!#bR+p+01A!#bU:a!#bU5p!ya$!#bX1~f}!#bX-af!$sm$!#bX&}!#bX4}!#bX1!s}'!#b[+|!#b[~!#b[OS81g01gUS82!~e$!yk5VQ1iQ7rO2S83O4Q7zQ7~Q7~g01hfS84!%{[+!s[-83Q7}fhf0O8Q1C!#3c%kf0O3Q6rQ1Cfl!s=$!t;,Up+01T!#AN/SQ7wp!#3C:p!#H2+7|p!#c'sQ7qfsOS!xF$5i372c0pB0137fY!#;:237!uA2!#jg%7xf0O5S85f!#X:$|i382c!#Ej$!%kd$j5S86Q1FQ7~Q81Q1CQ85g01kHS87!st+!sy%Q7u!tF%!|z$i!s%$l!#7;Rt!#7;$88!}C%Up!#AO5Q73Q7g!s+%p!#g+w!#7:Dt!#7:$t!#7:&v!#7:0v!#7:888!#7:8!#A=2P!s62V!#7:?uQ88!#7:>S89!s1$6!$YT$!{79f0O2S8:f2O!}w'?O2!x8089!sb/V!sg$Q8:f3!sX,!#s}/!tH$;!sZ6!#8Q~!#8QXc!z?%!y+$O2S8<p+01bp+01a!#8W+]p+01\!sP,AO2!#8W6!#I=7p!#8k:!#8W0E!#8W:e!#8W9D!#8W1p!{C+!#8]-e!s8$!#8`-!s7&!#8c1!s<&!#8f3D!#8f-p+01A!#tF~!#tFU!#3p$!#3mMv!#3m%=!#3m$Wp!z\+p!#4~+!#>1$uO2S8>Q7gQ!s+$p!#=}Np!#4%P!#3}Dv!#3}$v!#3}&x!#3}0x!#3}9=!#3}8Q!#3m1R!s62X!#3}?wQ8=!#3}>!~X/!#}_$Q8:f5O5!$$b%!wu=3!wu3w!wu&?!#~U-p!wz1Q78Q7g!s+%p!#BoSp!wpO!wnEw!wn%w!wn'y!wn1y!wn:?!wn9R!#Hq6!s6-Y!wn@xQ8?!wnK!#Fk&!wM$1O2S8@f6O5!#7~/7O2S8A!s\/Z!sa$!#7~~!#7~Yg!#7T+F!yQ%fp+01e!#7{+ap+01`!sM,EO2S8B!#7~6!z38p!#8::!#7~0I!#7~:i!#7~9H!#7~5!zb%!#7~-i!s8$!#7~2F!#7~7F!#7~5H!#7~2E!#7~~!#7~U!#3%<5!#3%2y!#3%%C!xV%!zQ%p!w~1!#7x%xO2S8DQ7gQ!s+$p!#=AIp!#3=^!#39Dy!#39$y!#39&{!#390{!#399C!#398TO!#_?5!s6-[!#39?zQ8C!#39@!w`=6!w`3z!w`&E!w`%[p!we6!w`&yO2S8F!w`$F!w`&!#B$Kp!we]!wcEz!wc%z!wc'|!wc1|!wc:E!wc9U!#IU6!s6-\!wc@{Q8E!wc=!#7>-!#F0&!|@%O2S8Gf:!#7t1;O2S8H!s\/!#XO$!#7t~!#7tYk!#7M+J!yb%!s=$i!#7t+ep+01d!sM,IO2S8I!#7t6\p!zI;p!#805!#7t0M!#7t:m!#7t9L!#7t5!zn%!#7t-m!s8$!#7t2J!#7t7J!#7t5L!#7t2I!#7t~!#7tQ!#fQ$f0!#3:88!#3:2|!#3:%!xV&!{/%p!wy1!#3:%{O2S8KQ7gQ!s+$p!#=2Dp!#3Dl!#3@D|!#3@$|!#3@&~!#3@0~!#3@9J!#3@8W!#Hp6!s6-^!#3@?}Q8J!#3@6!wX69!wX3}!wX&L!#dT-p!w]1Q80!wN$0!wN&!#A_Fp!wShQ7hf2!wN@}!wN%}!wN&p+01@f2!wQ-!s81EQ1F!$s>$!w['2Q8L!w[9X!#H]6!s6-_!w[>2f~Q8L!w[5!#77-!#Ez&!w_%O2S8Mf>!#7m1?O2S8N!s\/!#We$!#7m~!#7mYo!#7F+N!yc%np+01m!#7m+ip+01h!sM,MO2S8O!#7m6`!v~$p!zO;p!#8%0!#7m0Q!#7m921!#7m9P!#7m5!z~%!#7m,21!s8$!#7m2N!#7m7N!#7m5P!#7m2M!#7m~!#7mZ!#32-;!#321p+01@!#35%P!xP%!wn8!#7g%~O2S8QQ7gQ!s+$p!#N&Sp!#3I]Q7hf4!#3?>p!#85$A!u>%@!#3E,Bf4!#3E1!s8,EQ1Ff4!#3E-4Q8P!#3E8Z!#Hi6!s6-a!#3E=4p+01AQ8P!y7/!w`,<!w`6!&D[%8R!uH%!#3c$p!we1!}1,@O2S8S!wc$S!wc&!#AbAp!whmQ7hf5!wcCA!wc+A!wc-Cf5!wc2!s8,!wc$5!wc/5Q8R!w:'nQ7Uf1!$G,$!wZ<\!s62b!wj>5p+01BQ8R!wj,!#7N-!#F2&!ww$=O2S8TfB!#8+1CO2S8U!s\/!#Wn$!#8+~!#8+X23!yR,!yx%2!s'$1!#8++mp+01l!sM,QO2S8V!#8+6dp+01cp!#:k'p!#8@?!#8+0U!#8+:5!#8+9T!#8+5!{3%!#8+-!tf$R!#8+2R!#8+7R!#8+5T!#8+2Q!#Hs~!#Hs[!xA+!#3D2CQ3!$GY$!w`;Q8<Q7g!s+%p!#MzNp!#3>bQ7hf7!x_$79!#}8$!u33D!#5Q%W!u6%!yu8!zV,!}'$X!uC$X!uC&!#PDPp!uH^Q7hf8!$>Z$!#5R=E!#5R'E!#5R,Gf9O3S8Y!{E0!s;$!s8$G!#5N+!v7'E!v7&Z!#5[/5!#5[1_!#5K1`!s62f!#5[=!#eZ$Q8Z!{R'S8[!#5^0!#C{%8@fF!#5T1GO2S8\!sR/!#UN$!#5T~!#5TY7!yU,V!#5T$6!#3z$!#5T&21p+020!sM,UO!#y<7hp+01!z2$!#88$p!#5e?!#5Q0Y!#5Q:9!#5Q9X!#5Q5!{8%!#5Q-!uL%!#5Q2V!#5Q7V!#5Q5X!#5Q2U!#5Q~!#5QQS8]!$U8-i393ms1pB0139!}8?D!}8+D!}8-Ff8!#?d1!s8,EQ!s3$2S8^!}?,8Q8W!}204!}22^!#Pb6!s6-e!}2>8p!~A$8W!#?g-lQ8YQ8[!}86!{8$!#6<5F!#8I,!zS8Q8BQ7g!s+%p!#NQIp!#66gQ7hf:OSO2fFO5Q!x9'f0!w}<G!w}+G!w}-If;!w}2Jf<!w}/<O2S8_!w},<!v9&H!#6>%`!x208!x22b!wz2c!s62i!x2><!u^%8`!x2'!tu0K!~71!tk%=!tk&I!tk&a!tk09!tk2!t[3d!s62j!tk>!~+$JQ8a!tk%!yj/!#Cs&!yj:J!yj-!#7{$p!#5S0Q8I!yj$I!yj&!#D7Fp!y~hQ7hf>!yj$J!#:-1KO2S8b!u\/!#Wg$!#:-~!#:-Y;!#9_+Z!#:-$:!#8W$!#:-'5p+024!sM,Y!#:-8lp+01kp!wm;p!~m1!#:-0]!#:-:=!#:-9\!#:-5!xD%!#:--!s=$Z!#:-2Z!#:-7Z!#:-5\!#:-2Y!#HY~!#HY[!v3'Mf?!#49-@!#Qv-@!u]&L!~I&c!~I0<!~I2f!~92g!s62m!~I>@!tY$Q8c!~I'!t^'A!t^/A!t^&M!t^&d!t^0=!t^2!tN3h!s62n!t^>Ap+01NQ8dO4!#4#/!#BF'!#4#9N!#4#,!}t%p!{L1Q8OQ7g!s+%p!#BeIp!#4;gQ7hfBOSO2fN!#4#1OO2S8e!u\/!#Sb$!#4#~!#4#Y?!#3X+^!#4#$>!~P%!#4#'9p+028!sM,]!#4#7!}a%op!wm;p!#4;0!#4#0a!#4#:A!#4#9`!#4#5!xD%!#4#-!z2$^!#4#2^!#4#7^!#4#5`!#4#2]!#4#~!#4#[!~5$C!~5/D!uK&P!~5&f!~50@!~52j!}}2k!s6121!~5>Dp!{p$8fO!#ds/E!tO&Q!tO&g!tO0A!tO2!t?21l!tO22!tO>Ep+01RQ8gO4!|~/!#;t&!#3\9R!#3\+!}Q&!{%2Q8VQ7g!s+%p!#<;Ip!#3pgQ7hfFOSO2fR!#3\1SO2S8h!u\/!#Qj$!#3\~!#3\YC!#35+b!w+%B!~,%!#3\'=p+02<!sM,a!#3\84p+023!wm<p!#3p0!#3\0e!#3\:E!#3\9d!#3\5!xD%!#3\-!z0$b!#3\2b!#3\7b!#3\5d!#3\2a!#3\~!#3\Z!}~%G!u>&S!|>$!}{0C!}{2m!#>K6!}{-4!}{>Hp!#g/$!t:$T!}R%!~,08p!#ZR$!~,:U!~,-!yM8!y~,TO2S8i!~:$i!~:&!#:IAp!~ImQ7hfI!~:$UO5g01lY!uX%!$c7%!#ZX$XfJ!#R[%VQ7AO2S8!t`$OQ2Lp!vE%!'[P'p!#]-%!%E5,p!$<T$!%E83!sd&W!%9s,!s6$O2S8k!%9y-!t|$!%l18!tb%!%E>+!s6$O2S8l!%?}-!u`%1!'[JE!%9t%7W!&MnG!%tI+e!'Y/8g!&LcG!'Atah!%j\/!%hJe!'S'5!%8tZ!%Ga@!%me$5!%me$8mQ!'2`8!si?!s[&!%nV&7BO3S8n!%ho3!&tpiIQ3f!$b:$o!'&E$5O2S8p!#6q$Q1Pf4!%8k,3O2Q!%hw%Jf4!%8^$6!zf&Jf5!s7$!'RN$7A!zW3!s+8!%8F=!#f;%p!#=S&!$5j%!%8G+2=O2f}p!#m?&Mp!#WW&P!&uL<!tx%!sk/9O!'v6$Q8jO2eQ1:Q4AQ!'-t/2:O!'-t-!s5%J!~E%!#3@$qQ4CO4O1f@f1g01miS8r!&1B,!sR$X!sR&sQ4!&bq%4D!s>$O2O2S8tO1S8uQ3YQ8t!sk$nDS8v!sh0Y!sh$!&x9%!s[$w!so%8wQ1O!sm%xQ24g01n^S8yQ8wO1!s6$203S8z!uI/<O2Q!se$!sE$1BS8{!uY/<O2S8|!sH$g022SS8}Q!s6&!s$%!#4U%X!#5|1XO2S8~!#6#2Z!#6#<Z!#6#1ZO2!#5|2\!#5|<Y!#5|1YO2!#5y2[!#5yB2!%Hl1Z!'A-6S90!&\t>ef4!%zm,!%zy7!#6>%4Q3dO4O4S91!'-Iw!#4+&!%TT3S92!#5}A9!'?G/!#6#D!%zpa!%Iz$6`!tn+3!#7@Cl!%HlB!uZJ!%zt'94!'NIV!#6M$!y[0!}]'f0!$AM$1!#Ev$1f0O2S95O2Q8oQ!#6S$3G!%HN$96!s\,4!s\%5!s\%5!sG&7!#6>?!#687!#62$!#AK$!#3/%6O2S98p+01]!$55%p!#mH&OO8!#5~;8xeO3O1i3:2HrpB013:Q8ueg023kS99O4g024GQ!#md18s!~d%!#mZ$Q4DO2e!#Fv%N!s+$Xf:O:!#w&0JO3g025Up!#ed%1Y!&CF$!#@p%8q!s3+!#_&$!u5+K!#Ab+_O2S9:Q8l!#4%2X!%a<69;!#4m+UO2S9<Q8~!#3}2Z!%a;69=!#Cg+mO2S9>Q8k!#3y2Y!%[v69!&u[$!%[s4!%a2D!%`DJ!'7L$!#>h,!&6%M7D!'At%Jf2!#=R2!&5o,p!#<v&!yy$N!%_h?!x,'O2eQ9:Q9;Q9<Q9=Q9>Q!v'%!v$4H!&<tI5!%V</!%^GA9!'D2$If0f0!uK$!s;$A!uB&O1!u8;f?O>!#QA%:!x`&AQ6!%\x&!ze%O5g0277S9B!#K#0;f!zW%p+01Uf1p+01HO8Q1lg028KS9CQ1F!sI&Q1J!&^E%UO1!zk%4Q!sG&Q!#q1$VO1Q4_!sL4O2Q1l!sQ&M!tp&!sr'V!sr3M!sr&W!sr/!sL-!#XO-ZO!#g`/!#VA&!#XL~!#XLWJ!#P}+i!#QK$Ip+02H!#XL+Dp!#Xs0hO!#XL7;!xS'!#e[%p+027p!#[?'p!#RH0!#XL0l!#XL:L!#XL9k!#XL5!#Rj$!#XL-!y3$i!#9Q,P!s7&!#XL5i!#XL5k!#XL2h!$nI~!$nIT!zT%Op!#6,$!zu'X!zu3P!zu&Z!zu/Y!sL+g029US9DfQ!v%&\!&4^$9!+aN$4O1S9Fg02:fS9GfQp!#D>$!t<'Z!sn&Q9EQ9Ff1!#8%%!+1R$S9H!#E-+\!#US4^!#9O7I!sj&!+1V$S9J!sj,^!#FX4`!#9Y7!#:u&!+1W$S9L!sj,]!#F^4_!#9c7M!#9c[48!#9cN!&Q0'6=O3!%rnP9!$U&$AQ4Y!'Tg'2!&\`%!#9q4S9O!|~%!#[K+P!#9t=9HQ9IQ9JQ9KQ9LQ!v-+1!&T6V!&SHP6L!%v4%9FO2S9PO!'mv-9!&T`&}!&Ba$3S9Q!vUP!s+$GS9R!uG,!&SI&Q6O!tB$!vg&Jf3!za&S9S!vq7!#Df$S9Tf0!{w&^!&q?$_!w-+O!&Lo=!w%5!&Sae9P!#=kA!{b&9F!&Sa+S9U!tm5S9VO9Q9VO5Q!$ec'!#eB$R!#31%]!&>N$!#eB&g02<5S9WQ9FO1S9Xf0!#Of$!#dw$S9Y!&%Q%!$f]/!sx%S!#u2+fO2Q!sQ,!#<D/_O2S9Z!#<G-!#kr$!#<G~!#<GYO!#;x+n!#<G$Np+02M!#<G+!#<W$!sM,m!#<G8@p+02?p!#{4'p+02<p!#<`:!#<G/21!#<G:Q!#<G820!#<G5!#n}$!#<G-Q!s8$Q!#<G1n!#<G7n!#<G4!t4$!#<G/m!#<G~!#<GT!zT+!#lV&`!zT,!#EW$<US9[Q1FfV!sH&a!#;{%\!#n7+9!&Y,$!{f-]!#=&'VQ9\Q6{g02=dS9^Q9]O1O1S9_!#Du1cO2S9`!{W/!wm$E!{W~!{W[S!{0+22O2S9ap+02R!z'%!{Z+Mp+02L!sP,1!{Z9!#EJ$p!~>+p!{n@!{Z15!{Z;U!{Z:4!{Z5!#E|%!{Z/U!s8$!{Z222!{Z722!{Z$S9b!{]14!{]221!#D~~!#D~U!{8$X!{8&c!#8&0Q9Xf3!{51c!{t'?5S9d!sP04!sP1eO1S9f!uq&Y!t/&d!t/$g02@DS9gQ!sK%h!|1+Z!sM&e!&Q&%{Q9^!t205!t2/!|M%i!|M2gO2S9j!|M/Jp+02I!|M~!|M[W!{{,6O2S9kp+02V!zv%!|M+Qp+02P!sP,5!|M9Hp+02Gp!#34'p!|a@!|M19!|M;Y!|M:8!|M6!#O_$!|M/Y!s8$!|M36!|M86!#9%58!|J35!$#p~!$#pZ!{l26!z`1S9l!|>%AVS9!sJ'7O2O1S9n!sb$!sR&1S9o!ub&]!{l&h!#9x%g!t/08!t/3p!|M+^!#R7+!|M99O2S9q!|P3r!|P2kO2S9s!|P/!#@U$!|P~!|P[[!{~,:O2S9tp+02Z!zy%!|P+Up+02T!sP,9!|P9Lp+02Kp!#37'p!|d@!|P1=!|P;]!|P:<!|P6!#Cc$!|P/]!s8$!|P3:!|P8:!|P6<!|P39!|P~!|PY!|V,mQ9qO1S9uQ!{p+`!{7&k!{p8;!{p3v!{p+a!s_&l!{p;<!#9?4wO4Q6rQ6s!&at$f=Q6wO3S9xQ!&Nj'c!#F_+fO2S9y!&Nx,1f=g02Bd!sa$O2S9!&N~+b!s]&m!s]$f=O4g02CBS9{!x|&1fc!s}&!&OL$frp+01@!sA&Q!#do,fG!sO&!tV&!&aQ'!&P-&2O1S9|O2S9}!#X^%n!#Z6%~!#X^+n!#Z6320!#Z66:!#y#%2!'#r%:1!sj+20O2S:!#Z9222!#Z96:3!tY&o!#Z9$:4!tY,o!#Z9321!#Z96:5Q9@Q!#hN%22!#hN<g02DUS:6!#Kk-6{Q!+e;,Q7U!'m}%:7O1S:8O1S:9O2S::!xN,!ue$!,GT$Q9yQ:;O2g02E@S:<!#VA&IQ1A!%n/%!'HX$AQ1Ag02EeS:=!'u0$0O2O1i3;1y!y<$;!sS%S:>Q::Q9yg02FCS:?!#W;+!s%,P!t+0!s19P!sS&3=!tH%FiS:@!tV+GLS:AQ1P!#vM%:BO4O2i3<1m!t[$<!sl$@S:Cp!$?R&n!sp%!y9':9Q1fg02H0S:DQ!%eP%!#Y2${Q6{!td;B!sl%Q6{f0O!#3a&0S:EQ:8Q1f!sD&1fO2O<S:FOBQ:;Q:;!s>&:;O2O<Q9~Q:0Q:1Q:3Q:4Q:5Q!#o`]!'0d$!+'Z+!#o`@:!'0Y$IQ!'0S$fO2S:HQ6MO!#ol&:I!zDDO!{I$9}!uE$!+wr+!{X$!#S52oQ9|!#73$Q63!%tp&Q4AQ63O1eS:Ji3=2_H!w{$=!vk%O9O7!#4B&!#3@/O4Q2ag02HUS:KO1Q1!x}$!%AK+`!#:V$!#59%1f0!$@5$!s@$5!sB%O4!s3&Q1Pf3!#3h'f2O2O1O2f1O4O2S:L!}O%!s|/f1!sb%4f3!#_3$!sb+!'9s$2f0!#q5$!t:&!tT&2f1O3!&rw&S:MQ:LQ1`f6!tR%!sI$3f2!sI,g02IT!#<n+O5f0n20010!s#$12!s-%0i3>3bs!z<$3>i3?3b!$pW%?!vb$X!{k%i3@4segs!s4$@S:NQ2aQ!vY4:MpB113>!s+$?!xu$X!s2$<!s+$@S:Of0Q1Ffe!#6+%!&t-$2JeS:PQ6xO3S:Qf@Q8r!w|&!sN&:QO!&qC-!s;%!#7z':Q!vU&@O4f1f2O4O!'Q?$|!sZ&d!#6S%~!sT$PQ!&u?$6vf?!$EV%79!#3R$!#6U$3NO2S:!%+d'HQ1Fffp+023f0!xt&!$7L2UO!$7L$!sL$O2!#?n/3Q1Q!#?n&!s=$6MQ1OO!,S[,!#9,$Q1XO3O2S:S!{L%i3A1z!w6$A!v/$H!v/+2Q:R!tW:T!tW-2O2S:T!tZ02!tZ$Q:RO2S:!'GS+Q:R!tQ&OO2S:V!ti+!s?,XO3S:WO2S:XO2S:YO2fLQ8rQ:TQ:Yp+01g!s4$UQ:X!#;S+_O2S:ZQ:!#<532!#<57[!s`&!#;d$S:\!#;F'!uB%]!#<524!#<57^!sm&!#;g$S:_!sm,1O2S:`!#<823!#<87!,6V$!$&0~7?!#l&/3r!#oKR:!$Q7$!$&>%Q1Pf1!$AD%Pf2!$L|&!uK'!#oS+:c!#[V%p!#y{%1h!#oS=:Ue!xI$VQ:WQ:ZQ:[Q:\Q:^Q:_Q!vC%!#9f>!$6&C!#oZE3s!'1i4!&b@C:d!v7$!#uy$P!v:%3NO!'-=&j!v81S:e!v2,1gO2!v,=VeQ4b!|#+!'zh&!|o+!#3D$fQ!'zv,Q:f!zg&!|a$!s3'!#IR&Q4i!s;'Q!'zh0!#3H'!s{%!';w$S:hO2Q1{Q:h!{e0Q4oQ!sI&Q!'zf0!sm&!+_+%:!'<I$S:!+_u%:j!'zt/Q4uQ!sI&!'zo-!sj&5!sj&k!~u,!s]'yQ!s<'!'zx,!s]&6!s]&!+J=$Q:l!s],_Q!s<'!sW/7!sW&m!sA+4b!so%1mO2Q!+-V&!sQ%!+-Y,!s7&!+-\&!s5,S:n!w80!s@,Q!+-T0p!$i^$!sY$o!w/&o!#3#/Q4o!sK,Q!+-I-!sd%9!sd&p!v~&p!v~3!sK,!+-S-p!#QT$m!vu3!s>-!+-S,p!$x}$!t7$q!s3$!vq-!sC,!sS,<!s6+!vh%>!$$'$!+-Y&p!$lt$!+-\+!s7&_!vh-!s5'!ve2!s=%!+-_1p+02@!#8P%r!ve&r!#8D/!ve&!sK%!+-_1p!#ti$!sd$!+6c%:s!ve7!'}:%!+-_,p+02B!s<%!ve4B!sT2!t7%C!t7&t!s3$!ve2!sC%!sS,D!s6+!ve%F!~e1p+02G!~Z/!s7&U!ve-G!~^5!s=,!~`2p!#u_$!}f$u!ve&u!~U3!sK,!~W2p!#fP$!sd$v!ve&v!ve7I!~N4p!$4p$U!ve7J!~E4p+02K!t7&w!s3$!ve2K!~A-p!#oO$!s6&!'j'3fMQ5aO1S:xQ1lQ!++P'!ui$S:y!sj$!s%-20Q2Qg02L?S:z!$M<%6:!s+$;Q40O3S:{!++N1Q2[!sI,2\O3S:|!$bj$Q!si+!&oQ'!sr,LO3S:}!si,2\!s[&2RQ2^Q2`O2S:~!xW$!$][A!&|S&5Q2h!+U_$!s8%d!+V=34NO!'S0D!s=9!+%kW6Q!+%f1;0!#=@H6`!+%['Q!+%V%6!,2%+2yO1S;1O2S;2O3Q2z!#@x-!$MnB!$Mc86R!$2`C34Q36!$P?K!s=:!uwK!$0m%`Q3r!++_,!v&,4PO3Q35!uoN!t=Az!wp0!$5lK!s[/S;3!$`<`S;4Q!}E25P!'k0'S;5!#3#$f!+#@'Uf5!$`5$!~}+!#5B&!$QJ'!#6&&!sc'Q3z!sd,6!sd3!t,$5Q!,l$$!s3$4!#Kr$;6!sI%!s+8!$`e=S;7f0f6fK!#id$RfJf;f1fPp+02C!+hW&!s+$!'ko~!'ko~12|O4!s$%Q!+z9-:RO2S;!&M`%DO6g02LkS;9!#Pj+feQ;8p+022O5S;:eQ;:Q79Q1BQ:7Q1Bg02N:S;;!sW+Vf!&6P%Q:gO2S;<p!$F%&!'r6${!&K$$R!'zQ&;=O7!yo$!#UX$!+B~$PQ6{Q:7O1S;>!sR/?O2S;@!yV$cQ1Ffg!s~%;?O4S;AQ!-#&%p!#xy&!s@'B!#;@'!+TK&p+021Q!sv%Cp!#To$S;DQ1I!v=1fO2S;!&-T$2!tP$FO2Q;!ty$;AQ;Bp+01BfgQ!#hU-KQ!'my$!s:-!'n$$!v$$!'n'&!#]c&!'+u+30O4p+01]!#jV%=Q8vQ;DQ;FQ:6Q!tk%!u0'1PQ1}!v8/GO2S;H!u@&Q!#e_<:>Q;CQ;HQ!#e0^:!vQ$1!tY%!#dE&21O2Q;?Q;G!t&bQ;>Q1}Q!#e,M:E!zK$}!#dm&}O2O<S;I!v?'!s-+!sF&!vU,JOBS;KOBp!$-c&3!uF,3O2O<!#VU+_O2Q:`!#W{23!#W{5!sZ&!,B$$Q!#W-'3!$H<325!#C\/!sd02!#I1$:]!#W_24!#W_5!vB&!#W\T3:!#TBO5!#;8&1!'<5,!vi&L!#AM$!'<4T;!$G0'IQ6M!'j1'Pf1Q;G!';z;;N!#Tj$7p!#To&J!#Wv<O4O3O4!#aq&PO2S;Og02OMS;PO6Q!#4m,UffQ;E!x}+1!#4:%;OO1S;Q!uf,O7p,3SL!{o$!$,m$Q7dQ!#5D$Sp!$7Q'p+02!}i$OQ9aQ7g!s+%p!#|<Np!$7]Ip!$V/:!#5|&:Pf!sn$4!#o:'m!{S$:Q9aO2f2g02Pk!#8&-Q1{!#7V&!,Dy%RQ12Q;1O1S;RO1S;SO2S;TO!#o,$@S;UQ:6Q1{Q;>Q;TO2S;VQ1{Q1}!s4&W!#4G,!~&1{!s=&:=Q95O!#hZ$!#rp&;X!~p&;IQ;TQ;T!}}&;T!~E%Y!|@,_O2S;Z!|C$M!|C3!#bZ4;[!'=y%!u>%\!'=q+;S!#N5$1X!t4$!sV'!%Vs%S;^!'=f/;Sf!'=f2;_!'=f/!sk,!z|$NS;`!u'&!,&b%;a!#3-+6!#3-48!#3-5S;b!sj&5!#Ui$;c!sj,5!#y1-:n!s`3dQ6\Q;]Q!$M5_61!'8f2;RO1O3S;e!$MHB;Wf!'y{,31S;f!}k5p!'4},O4Q;VeQ;OQ!}g$!zc0IQ1Wg02RHS;g!#a+$p+023!#vb'!#4S-h!$YV&!#q5'CO2S;iO1S;j!{-'Q!$3T'BO2O1S;kg02ReS;l!zd%!'e[$13;Q1Ig02S`S;m!s=%!#Ee$O1g02TG!+4p'g02TeS;nO4S;oO4S;p!s_%U!'J]$Ig02V=!s1+W3S;qO3O3S;rQ1WQ!uK1;>!uG1sO1S;!+_m%;ug02WXS;v!ss+XKS;w!s4+Y!#6e&!t/'xQ;uO4Q;jQ6{Q9XO1S;yg02Z6S;z!#<l$!zn$@Q;m!#<{&VQ1BO!#]%%O1O4S;{Q;w!sS1{g02Zc!sX-!v1%[Z!sZ&O3S;|Q6{Q;iQ9Xf0O7S;}O;i3B5lemma!~]$Bf8Q4b!uu02!uu$S;~!ux-<0!xA'!+n7';t!#]j-Q!v=&O2Q;u!#eW0!s@&!#]\1!tA04!w82O1S<!t>%S<2!#3'$<!#o?0Q4oQ!sI&!#]w1!t#05!t#6!#?3$S<4!#;I$<4!#e{3!sI&!+mn/!s|/6!s|6!+O3$!#f51!s<'!+my-!so/7!so66!sY%<6!#fG-!s<'!si58!si4!sP+!#_,$!#d{&!#fV,9Q!#fV1!#da$O2Q:p!#^{39!#fI:!#dh$S<7!wg&7!#fI6:!#fI4:q!w?%:q!#^n6;!#f<7<!#f<9<!#f<7=!s<$!s0$!#^k1=!#f91>!#f91@!{K1p!#d6$!#f90A!{O':s!vK4A!{Q7p!#dN'S<!+f9$Q<8!{43!sK,!{60:t!vK&t!vK7C!zf4p!#dw,!vK3D!zK4p!$TE$_!vK%E!vK2E!z2-p!#eg$!yp0!#dG&!#ew,IQ!#ew1I!#Vs&:v!vK4!#dI&!#em3!#d4$S<!+UX$Q<9!#=//!vK&!#dY&!#em,:!,/e$Q:w!vK7K!#e21!to%!#d]&!vK3L!sT2!th%M!s<$!s0$!vK2!s@%!sP,N!s6+!+Pb9Q:6Q1IfIQ;yO2S<:!s3$g02\IS<;Q!$cq%S<<O2S<=!#Pz?fIfI!#C4$fIO2S<>Q;yQ<<!#OBQ9X!sZ'A!s],9W!sL/!se$Q!tl$!$|A$0120g02\fQ9FQ9F!#Da%9FO2O<O<S<?O<S<@g02]SS<A!z8+fJ!#4q/S!#9g$<B!#9g-CO1S<D!w',!sa;1}O2S<E!#5W-!s['S<Fg02^:S<G!sf,I!sf0R!tI&H!tI/IO1S<JO3!s[=!vc/}O1S<KO2S<L!sk/MO1S<NO3g02^dS<OQ4dQ4dQ3=p-0Q4dO2Q1V!s1%Q4dO3eO3S<P!xU-V!#D?$!t8/!s9+Q!#I:$!tj%!$5Y$!#IC0<Q!y&$<>Q<JQ<N!xD'!s%';g!xu:!s?$!$:e&!$<v%Q:AQ;gf0O1O!$Gt&0S<RQ<IQ<M!#W'b<HQ<L!#XteR!w^%!#VT'RO2Q;>Q<KQ;IO!yn+!s-+;JOBO<O<O6fKO4Q<FQ<!,#1+!xZ0T!#<M5!+ea&LO2f!xg$S!ze,!sj91}!sj2!sY,S<TQ<G!s_,<D!t/,KO2fJO2S<UO3!t%9SQ!z9%V!z9/WO1S<XQ!s\$<OQ4eQ4e!z7'e!z7,eQ4e!z7&Y!z7H<QQ<DQ<X!yeO<RQ<CQ<W!y?dBQ<V!y?fS!vT%!y?+S!y?GQ<UQ<U!{~&<UO2S<Z!yS$PO4Q<Tg02_J!#7X+[Q24!#:2&!s:'\!xL'<Q9FO!$9~+9FQ1XO2S<]!sG,!$9c$O2S<^!s5$A!+|hD!#vZ'!#w7'6<!s8'!#vU&:|!+{v,!#w4,!+}B7[!sM'!#vsL!%F#&6Q5r!,N7,!+{B$!#vx/!s?&pf6!sa42e!#j]%!#_8@g02_lS<_!#u+N!+bPB39Q5w!$y~+S<`O7!%GqW9!,O+$!#ri'<a!+`M$!#u}Z!+{^Ig02`PQ1!'w{044Q61O3Q;L!z3$!#v:28Q4Q!#v:S!tt`Q44!tT6;2O3S<b!+G]&!|A$c!#zgd!+yUB!#zg%!,%@M!st?<c!#xQ0<!%LU+4!'k{i!s+$!+f?/S<e!~}@4!+yd%!#>i$Q9FO3S<f!#4-$<]f7!~=$!+fZ'!#9Q&f4!#:Q4!#:4'6!#gT$!#;:'!sd'f5!sJ,8O2S<g!+gC2;Q1{!%,s'!s[&7!#yX$4<!sM%!s+>!#yQ=!s+$!+yW5S<hf!$X$$XfNO2S<i!v$+1XO3S<jQ<\fAfOf@p+02Wf1fNf2f3f!&V'$2E!+y?'3C3z!,cb$3Ci3D3H!s3&Di3E3H!--a$3E!s+%!%/b%!#zd~!#zd~12|O2!#a;';ZQ;[Q6VQ6YQ6ZQ6[Q;aQ;bQ;cQ!#cg$!+Ti7!'yN~!'yNY!'xy~!'xy~!'xy72sQ!+PH+!'xfoS<k!x>6!'xi'7\Q7]Q7^Q7_Q!'wr$7aQ1If8Q6WO!#jZ1!s+J!~6DS<l!%9`&27O1p!#q/&:p!#[v$!$Sj+]!#TJ$9p!%MZ&^p!%s,&ip!%sK&mp!%2>%20!'x:Wp!$RS$!$^K$2!+P#$O2eQ8vQ1!$L?%!#dx+Q!#6D-!#j-+BO2S<mO1S<!%5~%!#bk%!$%M$;<!$U}'!#kK3PQ;hQ;j!%vJ%!#jk';kg02a3S<o!wx%!#j\'!va$0S<pQ;m!sA/00!#IO+!#jw5abS<qO4S<rO4S<s!#iP$b;S<t!sn213;g02bf!#?h$cS!sB$X!#Go+!y[,f1f0!s0+2Q1Rg02d;!$fZ%<u!tE$d\S<v!s9%i3F2y'n0113;0003001013F!s'$!sm-<v!,_@$Q3MQ<uO1!sW9i3G2x!ss$20!sB,G!s'$p!#S@/wQ4gQ1!#Vd$!v++e=S<xO9O2S<yQ;pO4S<zQ2vg02efS<{!v-2Q<y!sb-fY!sE$!s6%O2S<|Q<rQ;pQ!s^$!w<-!#M~+|Q<qQ;og02gFp-0Q<q!#=w%;n!uc%!u%/g02ghO4O8O8S<}!y7$s!y7$!s1'yO2Q!#pc&!#mU%!tr%!x7'!tG,yO4S<~Q1Pg02h^!x92!v96Q<xg02iIO:S=0Q;sg02j0S=!xe$;sO2Q;jQ;yQ;}O;p!$W|&5Q!sF$!z}&O=p!#nE&!$oX&Q<0!#^R$=!|$/!|f%9b!#RG,=3Q<<O2S=4!sN'!$0`?=2Q=4!#Q>c0Q=3!$0Ic~Q9b!#R'e!#3'$!#R'+2!#R'$1}!#R'<!#aQ%<?O!$$4'24!sh,4O2O<Q<[Q!#Q2&!#{C%!#}p$Q!#{@'4!$v~46!#iH/!#3h%!#>j,!#Ez;1!+lX<40Q!+9u$!,NWT4Q5q!%pa:!sO05!+Al%7O2S=5!-3=R!#Q:Q{Q!#Pe><aQ5~!#KNc!,IN%!-Y#-4O2S=6Q6fO3S=!,x#J!,vSD!,II,!sj;T!uA`=7!&%<U!#R^-62Q;LO3!,O5$!sq/!#Aeji3H4__x7pB013!s@%!#N^%S=8!{Y@4Q1lf7Q!#NK,8!#M,$IQ3HQ1J!&&/$O!$/H%!-1;$IQ!-UH'8!,gZ'O2S=9Q1If9f!#6&&J!sE%!s['!#?z&f6!#O=1f7!+<f$!#C0jpB1!u|$!#NF+S=:f0Q;6Q<\!#CH%6!#CH$7Q1L!#CA-\!#@`$:f4p+028!&X;$Up!&'O&g!#CO'oO?!#C;+!#C/5!x'$3DO4!#L3+O3f0fLfSf1Oe!%87&h!$E[0UQ1!&9r,!$8p~!$8p[Q7hfgOS!%cE%j\S=;!u:3!u12!tt,!tVQ!$G~%;QO2S=!sv$6p!#8S$XQ1XfgQ1@Q3Y!$6I$S==OJO3Q!+'_-tO2S=>Q!tn-Wp+02V!&=m+:iO2S=!tF$!sF$!%M^,3O2S=@!u-&!vcQQ!t{%!$?S$!t{&hQ==OJS=!']~-!t]'!%=e~!%=eX!'La+2CO2S=!ub$cp+02b!%=e+!|U$!'29+2BO!%=e7!%>4$p!{/;p!%@e'p+02L!%=e0F!%=e:f!%=e9E!%=e5!wy%!%=e-f!s8$Q1!%=e0C!%=e7C!%=e5E!%=e2B!+$i~!+$iP=CQ!+$d2!y~+!#3a,!{[/p!w]1Q!{]$Q!{c+!%BnPp!#3f]Q7hfh!#3a$Q=>Q=AQ=Af0!+&'+u!+&',v!+#h0!%EC%!uZ0!~B&!$0R%!u{%p!zP1Q9kQ7g!s+%p!zM6p!uq|Q7hfk!+&L&pB0137f!%8p$!+&F3!#4o,Xp+02W!uS-!+H;$!%H%34O2!uH&!txQ!#4i%!wU$6!#4i%iQ==f0OKS=D!#Ir%!tj%8O8Q!+'R$=AQ=C!tx$DQ!+'M+!%Q-$X!#550lg02kmS=E!&Mr128!%#t%S=!t{$!u_&!uG+7!uG+!wPQ!uG&;f0f1OD!tN%m;S=G!tt+!&3-%Q=FO2S=!sz$9fl!,#7%g02nKS=I!&>y-[O!&AD/[O2Q=H!vJ&lf0O7Q3Y!~c,!+9{&2!%84$!+-K=lQ!v459!v4+!um$!vp'!v4'8!v4+!zcQ!v4&<!v4+Q!v/-\!v/'JO2S=!t#$:fm!,&@&!v&1\!v&1\O2Q=K!v&&m!v&8S=L!v,&!++k0!}w'!++a?=L!sX/[!s]$!++a8!++W/!sP'!#<W~!#<WX!'QK+2G!~$%!x<$f!#<T+bp+02a!sM,F!#<T8!y0%p!#5>:p!#810!#<T0J!#<T:j!#<T9I!#<T5!z0%!#<T-!uW$G!#<T2G!#<T7G!#<T5I!#<T2F!++T~!++Td!}v7;!}v+Mp!zF,9t!}l&!#9[P!}l&>!}l8^!}l'MO2S=Np!~=$o!}l9^!}l1^O2Q=N!}l&o!}l8!|[/]p+02\!+&Z9!u{7<!u{+O!sa$p!%[w0;!#4s'!#<gP!v,&?f0f2!v,4_!v,'OO2S=!tU$=fp!v,9_!v,1_O2Q=P!v,&p!v,D!#G,%!+$g/!+$]/2_!sM$!#4+~!#4+Y!'MK+2K!#4+$kp!~U$!#4+'fp+02e!sM,J!#4+8!y%%p!{H+p!#4@?!#4+0N!#4+:n!#4+9M!#4+5!yF%!#4+-n!s8$!#4+2K!#4+7K!#4+5M!#4+2J!+$Z~!+$Z^!}%7>!}%+Qp!#Ni5=!}%+!#NC7p!}3;!}%&Af0f4!}%4a!}%'QO2S=Rp!}R$r!}%9a!}%1aO2Q=R!}%&r!}%:!ug@?!ug+Sp!}%-!ug'>!ug+!#Q1<p!ul6!ug&Bf0f5!ug4b!ug'SO2S=!s9$@fs!ug9b!ug1bO2Q=T!ug&s!ug6!#3F-!#>A%!'|[/!'|Q/!#TI%!#3h~!#3hX3!'K_+2O!#3h$op!~9$!#3h'jp+02i!sM,N!#3h8ap+02`p!xI+p!#3|?!#3h0R!#3h932!#3h9Q!#3h5!yI%!#3h,3!uE$O!#3h2O!#3h7O!#3h5Q!#3h2N!'|N~!'|N^!}#7A!}#+Up!wf+!x5,@!}#+!#[<Fp!}1+!}#&Df0f7!}#4d!}#'UO2S=Vp!}P$u!}#9d!}#1dO2Q=V!}#&u!}#0!uV9B!uV+Wp!#HU5A!uV+!t,$!u[L!uV&Ef1f8!uV4e!uV'WO2S=Xp+02Cfvf1!uV7e!uV1eO2Q=X!uV&vf1!uV+!#3,-!#=d%!'x=/!'x3/!#KD%!#3O~!#3OY!'E$+2SO2p+033!}x%!#3O'np+02m!sM,R!#3O8ep+02dp!#63'p!#3c?!#3O0V!#3O:6!#3O9U!#3O5!yF%!#3O-6!s8$!#3O2S!#3O1<E!#3E0U!#3E2R!#3E~!#3EZ!|g5D!%[}&!wN+Q=!'U8%!#QmBp!|d1!|Z&Gf3f:!|Z4h!%6Z/!tI%!'bu$!~4%Yp+02Ffyf4!|l7h!|l1hO2Q=Y!|l&yf4!|l-!tC0i!tC6F!tC-Z!t~%zf5!tC7i!tC1iO2Q=Z!tC&zf5!tC&!}e/!#<'%!'r@/!'r6/!#IG%!~/~!~/[!'C0+2!'j]$37!|X%!~/'3!s;$!'/y+2V!~/9i!wg$p!#4k'p!~C@!~/1Z!~/;:!~/:Y!~/6!#LR$!~//:!s8$!~/3W!#>X7W!#>X5Y!~93V!~9~!~9]!{^,k!{^6H!{^+p+02If|f7!,e:%!#OI+l!'cL&!'cB$!w,$f}!s;%!w#$8p+02J!t+6I!t++O!'PG'!|\1m!|\1m!&~x&!sm0!'[v&O2!|v&~f9!|v6!#9R&!{$$AO2S=[!'ml,!'mb/!#F_%!}$~!}$[!'@T+2[!}$%;!{Q%!}$+6p+035!sM,Z!}$9m!x%$p!#3d'p!}<@!}$1^!}$;>!}$:]!}$6!#Ij$!}$/>!s8$!}$3[!}$8[!}$6]!}$3Z!&6_~!&6_`!#Xq/:!v;&EQ1Ff;O2S=\!v]/1A!'hQ$!vZ$;p+02M!{l6L!|[6!'he$!sn+B!'i/$!sn$<p+02N!sn6M!sn0!}I431!}I0!s5$!sk5N!}I2p+01Cf=!}L5!#8o'!{L$EO2S=]!'e2,!'e$/!#D\%!}L~!}L[@!|},!%$N$3?!{u%!}L+!s'$9!sM,^!}L831p+03!{3$!#40$p!}`@!}L1b!}L;B!}L:a!}L6!#Gg$!}L/B!s8$!}L3_!}L8_!}L6a!}L3^!}L~!}Lc!}8$>O2S=^!|H0E!'e>$!vF$?p+02Q!{[6P!|H4!sf+Ff@!sf+@p!$xn$!sf4Q!sf-!}-55!}-15!}-8R!}-6GfA!}-6!#8u&!{-$IO2S=_!'b9,!'b//!#C[%!}-~!}-[D!|_,c!}-%C!{W%!}-+>p+03=!sM,b!}-9!s'$4p!#3j'p!}B@!}-1f!}-;F!}-:e!}-6!#Ff$!}-/!sQ$c!}-3c!}-8c!}-6e!}-3b!}-~!}-c!|6'HfB!|6+Cp+02U!{K6T!|6@8!|618!|68U!|66JfD!|6+!s{39!s{19!s{8V!s{6KfE!s{$!|]/!#8Z&!{1$MO2S=`!'_f,!'_\/!#Cd%!}1~!}1[!&pF+2g!}1%G!{Z%!}1+Bp+03A!sM,f!}199!wl$p!#3m'p!}E@!}11j!}1;J!}1:i!}16!#Fo$!}1/J!s8$!}13g!}18g!}16i!}13f!#Oa~!#Oa[!{H0;!{H1;!{H8X!{H6MfG!{H4=p!#Kq$!yH$PO2S=afUO5!zy~!zy9!{3;!tf$`g02o]S=bg030gS=c!#]{2j!#]{+!y%$3If>f=f!#NA,iO2Q7gQ=!{Z$!{=1<p!}t+p!{LE!&I%'Of0g0321S=dQ7dO1S=ep+02mQ2wQ1:O1S=ffYg033?S=gQ1FO1O7O3!yd'i3I2t6pB013IO2i3J2t!$?=$JO2i3K2t!%m>$KO2i3L2t!s^$3LO2i3M2a!$V6$MO2i3N2a!sl%NO2i3O2a!sl%OO2i3P2a!sl%PO2i3Q2a!sl%QO2i3R2a!z$$3RO2i3S2a!%=a$SO2i3T2t!sB%TO2i3U2t!sB%UO2i3V2t0!s4$V!&d&/WO2S=!#5e/!#G}$!#5e~!#5eY!&vQ,kO2S=ip+03K!yP$!#5h+Fp+03E!sP,j!#5h8!|L%p!yVJ!#5h0n!#5h:N!#5h9m!#5h5!#K3$!#5h-N!s8$!#5h2k!#5h7k!#5h5m!#5h2j!$&g~!$&gRF!y1j!yg_!yd$bQ=bQ!#474l!#47,Lp+03K!#47%=i!#4,:>!y_P!#4,-Q!#3x$oQ=ff[Q!#3k5p!#3e%p!#3_%p!#3Y%p!#3S%p!#3M%p!#3G%p!#3A%p!#3;%p!#35%p!#3/%p!#3%%p!~{&p!~u&!wX~!wXMc!wX9m!wX-M!w]$f?!#8i0l!#8i<?!wgP!wb530Q=ff\!wb~!wbB!#7K/[O2S=!&}y-!#NB%!#7K~!#7KY!&}O,oO2S=kp+03Op+03N!#7K+!#>$$!sP,nO2S=l!#7N6Ap+03@p!x@J!#7N/32!#7N:R!#7N831!#7N4!#QS%!#7N-R!}q%!#7N1o!#7N7o!#7N4!t4$!#7N/n!$;7~!$;7U:!ya~!ya?!y^$e!~k9o!~k-!yd&A!#7E$l!~a;!yQY!~a-2Q=ff^!~a~!~a<!wG~!wGDf!wG830!wG-!s7$OfBf>f<Q=k!wG;B!wLP!wG63Q=ff_!wG~!wG:!#6z%!'Gk/!#T%%!#6p~!#6pY!$bl+33!wf%Sp+03R!#6m+Np+03M!sM,2O2S=m!#6m6Ep+03Dp!#9W'p!x0@!#6m06!#6m:V!#6m95!#6m5!#Ni$!#6m-V!s8$!#6m133!#6m633!#6m55!#6m132!#6m~!#6m~!#6mb!~C-h!~C92!~C-Rp+03QfDf@!#BQ,31!#BQ<!yMLp+03;!~M65Q=ffa!~M~!~M4!w@~!w@;i!w@93!w@-!}u&EfAf=Q=m!w6;!}bY!w6-6Q=ffb!w6~!w62!#6U&!'Ni-!#Tn%!#6U~!#6UY!$ll+37O2S=np+03Wp+03V!#6X+!|3%!sP,6!#Vl8Ip+03Hp!#9<'p!x,@!#6U0:!#6U:Z!#6U99!#6U5!#LZ$!#6U-Z!s8$!#6U27!#6U77!#6U59!#6U26!#6U~!#6U~!#6UY!~2-k!~295!~2-Up+03TfGfCf!+YX+34!#6L<!y?Gp!$%;+!~<58Q=ffd!~<~!~<+!w/~!w/2l!w/96!w/-V!w4$fHfDf!$+`+35!w/+<!w/3H!w4P!w/69Q=ffe!w/~!w/&!#6=&!#U^/!#Lz$!#6=~!#6=Y!,{v+3;O2S=op+03[p+03Z!#6=+!ws%!sP,:O2S=p!#6@6!#[G$p!#9#'p!#6T?!#6@0>!#6@:^!#6@9=!#6@5!#@D$!#6@-^!s8$!#6@2;!#6@7;!#6@5=!#6@2:!#6@~!#6@~!#6@P!~--n!~-98!~--Xp+03WfJfFfBQ=n!}|&>!}|3!y#Bp!~-1!}|6;Q=ffg!}|~2!vl~!vl%o!vl99!vl-Y!vq$fKfGf!+-++38!#5t'?f;!vv1K!v{P!vv6<Q=ffh!vv}!#5l&!'Yu-!#Gh%!#5l~!#5lY!$f7+3!-$a$3_p+03^!#5i+Zp+03Y!sM,>O2S=q!#5i6Qp!#Z%'p!#U;'p!#5}:!#5i0B!#5i:b!#5i9A!#5i5!#;X$!#5i-b!s8$!#5i2?!#5i7?!#5i5A!#5i2>!#5i~!#5i~!#5iG!}r-q!}r9;!}r-!#<'%MfIfEQ=p!}h&Af=!#;pf!}h->Q=ffj!}hw!v[{r!v[9<!v[-\!v`$fNfJfFQ=o!v[&Bf>f:!v[/N!v`P!v[6?Q=ffk!v[u!#rm/oO2S=r!#5G-!#QN$!#5G~!#5GYd!#4x+CO2S=sp+03cp+03!%QW+!#B$$!%%l+3!%QW8!#MZ%p!#8-'p!#5[?!#5G0!%QW:3!%QW93!%QW5!#;0%!#5G-f!s8$!#5G2!%QW73!%QW53!%QW23B!#5G~!#5G~!#5G>!}a-t!}a9>!}a-!x|%fPfLf!$@O+3=!#@2'Df@f<!y-/!#;JKp+03G!}k6AQ=ffm!}ko!vTru!vT9?!vT-!#?-%QfMfIQ=q!vJ&E!#8n%!#>sa!vJ-BQ=ffn!vJm!#5//sO2S=t!#5/-!#;;$!#5/~!#5/Y!%J/+3GO2S=up+03gp+03!%J2+!#AF$!%$[+3FO2S=v!#526!#Hg$p!#7q'p!#5F?!#520!%J5:3!%J593!%J55!|'&!#52-!u]$!%J523!%J573!%J553!%J523F!#52~!#52~!#525!}S-w!}S9A!}S-ap+03`fSfOfK!x|,@!#5%'GfCf?f;!x},!#;#Fp!$@L+!}]5DQ=ffp!}]g!vCix!vC9B!vC-!|;%fTfPf!$C0+3A!vC+H!#8H'!vC&T!vHP!vC6EQ=ffq!vCe!#4r/wO2S=w!#4r-!#7A$!#4r~!#4rY!%Ju+!uR$+03kp+03!%Ju+!#@n$!%Ju+3JO2S=x!#4o6]p!#H4'p!#Q}'p!#5':!#4o0!%Jx:3!%Jx93!%Jx5!xT&!#4o-n!s8$!#4o2!%Jx73!%Jx53!%Jx23J!#4o~!#4o~!#4o+!}I-z!}I9!%2U,3dp+03cfVfRfNQ=s!}?&JfF!#MP%!xj&!#:LAp!}I1!}?6GQ=ffs!}?_!v$`{!v$9E!v$-!tu$dfWfSf!+Q'+3D!#4K'K!#7j,!v2$W!v7P!v26HQ=fft!v2]!#4C/{O2S=y!#4C-!#NB$!#4C~!#4CX4!%KP+3OO2S=zp+03op!~l$!#4F'jp+03!%KS+3!%KS8!#<f%p!#7&'p!#4W?!#4C0!%KS:4!%KS93!%KS5!xQ&!#4C,4!yd$!%KS23!%KS73!%KS53!%KS23N!#4C~!#4C~!}8/}!}89G!}8-!#H&%YfUfQQ=v!}-&MfI!#LS'!#Go]!}--JQ=ffv!}-W!uoW~!uo9H!uo-h!ut$fZfVfRQ=u!uo&N!#7,-p!#<`D!ut2!uo6KQ=ffw!uoU!#3o-p!-8H%={!#3r-!x%%!#3r~!#3rY!%Ks+3SO2S=|p+043!~C%!#3r'np+03!%Kv+3RO2S=}!#3u6!#8s$p!#6\'p!#41?!#3u0!%Ky:4!%Ky93!%Ky5!xT&!#3u-!y1$!%Ky23S!#3u7S!#3u5!%L'23R!#3u~!#3uv!|{,p+01A!|~9!,t=,!#9R%f\fXf!$GA,I!#>%'PfL!#KR+p!#FtN!w'$!}06MQ=ffy!}0O!ukQB!uk9K!uk-!#Io%]fYfUQ=x!ua&Q!#6^-p!#I\T5!ua4NQ=ffz!uaM!#3c2DO2S=!/=u-!u0&!#3c~!#3cY!%MO+3!%MO$47!~-%!#3`&4!s;$!%MO+3VO2S>!/={63ip!#8W'p!#NU'p!#3t:!#3`0!%MR:4!%MR93!%MR5!xN&!#3`-:!s8$!#3`2!%MR73!%MR53!%MR23V!#3`~!#3`m!|j1D!|j9M!|j-mp+03lf_f[f!&5?+3L!#3W'SfO!#J^+p!#F'Ip!$D|+7!|t4PQ=ff|!|tG!uZHE!uZ9!,vI,!#;k%f`f\f!$Fw,M!uZ+T!#65-p!#HdN!u_$f8f4!uZ2QQ=ff}!uZE!#3H2HO2S>!&4?-!#J{%!#3H~!#3HY!$S>,[O2S>2p+04;!}q%!#3K'6p+04!%Or+3!%Or8!zC&p!#6/'p!#3\?!#3H0!%Or:4!%Or93!%Or5!xK&!#3H->!s8$!#3H2!%Or73!%Or53!%Or23Z!#3H~!#3Hd!|c1G!|c9P!|c,4!u\$ofbf^fZQ=z!|Y&VfR!#It+p!#E>Dp!|c1f:f6!|Y2SQ=fp+01@!|\?!uB?H!uB9Q!uB-1!uG$fcf_f!&2q+3P!#3#'W!#5]-p!#GiI!uQ,f;f7f3!uL0T!uL&A!uL=!~z3LO2S>!%}i-!#J'%!~z~!~z[!$Kc,_O2S>4p+04?!}K%!~z+!s'$!%QH+3!%QH8!wb&p!#5a'p!#36?!~z1!%QH:4!%QH93!%QH5!xK&!~z/B!s8$!~z3!%QH$S>5!~}3!%QK$S>6!#3$0!%QN23^!#3$~!#3$[!|[1J!|[9S!|[-!#QY%efaf]Q=}!|Q&YfU!#I$+p!#QFT=f9f5!|Q0V!|Q&C!|Q7!u16K!u19T!u1-!zf$3fffbf^Q=|!u1&Z!#5+-p!#F`D!u62!#h[%2!u1-W!u1&D!u15!~T3PO2S>!0E=-!#Hw%!~T~!~T[!%Rk+3!%Rk$4C!|z%!~Q+>p+04!%Rk+3bO2S>!0EC645!wU,p!#KS'p!~h;!~T1!%Rn:4!%Rn93!%Rn5!xH&!~T/!sQ$!%Rn23!%Rn$S>9!~T3!%Rq53!%Rq23b!~Q~!~QW!|=-M!|=9V!|=-!#Cd$fhfdf!$Ir,U!#;}'\fX!#H&+p!#P3Np+03_!#|?%4!|G-Y!|G&F!|G/!-dH%!t}8W!t}-!#R@%ifefaQ>0!ts&]!#4I-p!#R,T!#f]%OOf1!ts&Z!ts&G!ts,S>!%SI$!}|,!#GP$Q8:p+01TO5!~V3UO2S>!&V=-4<!s]$!~V~!~V[!%4Z+3hO2S>!tw$Hp+04G!~Y,!~i%!sP,g!#>+8!#>S$p+048!wy,p!~o;!~V1k!~V;K!~V:j!~V6!xl%!~V/K!s8$!~V3h!~V&=!~V3h!#>+%>!~Y1j!~Y3g!~Y~!~YSi3W4Hc2'pB113Wi3X3m!+p9%X!z@/!#C8&VQ1iQ>:!|d$1SO5Q6rQ1A!%T]43!%T]$S>?O2O!'l=$H!wA%1I!|7$!,%g'AfsQ>?p+02kO6!sL,Hp!~R$>?!,&k$!t28Y!t2&@!t2'!%VU/4=O!%VU-4=O2f0!%V:'2Op+01J!+Bm$3AfpQ>@!%Ar$6!sm2<!sm1<O2Q>@!sn,N!uJ$O7g034SS>A!t9$!~j%!tt%Z!tt$!tA,f!+;;%3Y!'2k03Y!'2k33[!'2k6!sd%[!+<_0!#T8$B!+0Z13]!+<b;3Z!'wZ%!sg'Z!,&_33\!+<l9!,mO[s!,mO/S>C!+iYA>!'dP$I!+|p$!x\%Ef!,m]+>!,oy$3^!+|o=7!~'&!w['!,m[/!xu'5g0364S>G!z=%2P!#De$!#U;&!tH%H!,2X+7Up+02LO!-=r/45O!-=b/46!s62<O!-=r3S>Ip!+#D$:!#3k/\!tB&JQ!24a+Q1PQ>JQ!,431!tY%M!tY2!tI37!s62=!tY5O1O1O2S>KO2O2f3f1Q!--~+!tb$]!tb&LQ4DO2S>M!te$D!+vR$>!sA$OQ24Q8yQ4DO1S>P!s4$!--v-4@O2!-0N$24Q!--q/4@O2S>Q!sC%8}Q!s1&!s$%Q<AQ1lQ!t@,PQ>LQ!,1D1!s%S:8O1!s$IS>RO1S>SO2S>TO2S>!}0$!t^4!,w]$O2S>Vg037JS>WQ>MQ>U!sO3!'?k,7AO1S>XO2S>YO2Q:=Q>MO1!+>y=;XQ4DQ4D!'je%!wP%ZQ>TQ>Y!'B/b>LQ>L!t#&>LO2Q>SQ>X!'{GQ>RQ7!'uS&!v0$<S>[OBO<O6f0O4S>\Q>V!#42%!2aq$S>]!#45+]O2S>^!#5_2_!#5_5S>_!sm&!2b'$S>`!sm,_!+?>33a!+?>6>a!sj&!2`L$S>b!sj,^O2S>c!#5k2!2`U6S>d!w90!-3t,!-3-x!#6H%!-2{'>e!'k\C!1`:+sQ7B!'g<+!-3-e!-2Yf>eQ!-2+^S>f!{[1lQ1IQ>E!+_\,PQ>E!}Z+!-2-%!-1{'3zf5O2Q!-1jVS>g!#9|$!#J5$Q98p+03bf4p!$e$&Qp+03T!-1c<i3Y3Hx0pB213YQ>OeO3Q!|5%>]Q>_Q>`Q>aQ>bQ!y}%!#<m=!1RsP!+h0H!yL&3Q33!yL-O6!wiA!wK&!1v^'!&o7%!wD&!1Pz,12Ef0Q98!#=Y&S>h!v@5!v9%!#Xx%!2Kl&!26I,Q>J!#H\+!#:`$!sK%!#=c+O3eO7!,er$!#=s$>HQ>I!#E5%:Q=eQ1:!#Fq-@p+04?!#Fq%!#Pp1>L!#Pf$=p+04<fofkf!/pi+3\!#Re'c!#v\$!#gj$p!#cOIp!$8d+!#v{%OOf7!yy%`!#Po%M!#Rd,2p+01Y!'1;$2Wf4Q7dg0383S>iQ7c!#D]+_O2Q>B!#6X2]!#E9<!2qw%>^!#6H2!2qs6!0k[/!zi$f2Q3`O1S>jQ3V!+N<C!1_%\!2kj5;!2mi0!36092y!#>%6k!s95lO2S>m!#6j'!tdB>m!0lX0!+P$$<f0f2Q3@Q3AO4S>o!|F5!#BJ&XQ!t?%pQ1{Q>!0kl$O!1KO0!0lLB2L!s_$QO2Q>pQ3X!x++!s='S>qO2S>r!xd6\!#K]1!-&Z43^!yJ=!-&W$Q>c!yJ3`!#KP<!-&G$!y~$P!y~3!#KF44b!uR+!2/a'3Q!'t7$>sO1S>t!s<&>lQ!'vH$3QQ4_!uq,uO2Q>q!+M40!sC$Q3=Q3^g039FO2S>v!#Uy$>r!wO$q!2w:%Q99g039lS>w!tW,!$d@&!+IY13bQ!+IY03b!uI&!uX&!s5%S>x!+Bt2!s@$Q!tQ'!y,&xO2S>y!t\$x!sn'99Q>wp!#bT$m!tY+!,6'&!+DB+3gQ!+DB03!1X{&!tY&!,6:%>z!tY4!sZ$!tY2!2n#%>z!sk'!tV+!,6r$!tV&!2Y?$!+I?-3!2;o'!+I?%3i!'zh'W!s5,S>{!tV4iQ1_!tV3{!tV&{!sk'!tV+!2ZB$!'V7;1!+1k3!,%>+2O3Q2]!+1U-7VQ7T!+1?5S>|!'_'E8!s6'dQ1Af8O2!'^[0!sF,!s+$=5f8!'_U,8!+1D%!2-`75q!sR3!s2/!sI$3ef8!-a'%O4S>}!,&KZ!+,oJR!+,o+!+,a'12!22w&>~!+,f,S?0!']nC!t\:!,+%U2r!,+%1!'^FIu!+0822r!+1f$!+0&/S?1!#G'C!+0,_!1Zi&O7S?2!vU~!vU33u!,/X2?3!vXI>m!+3j3u!,+T+S?!2mn&!+5C[>n!'dE_!1]6%u!'dE26RO8S?5!teE!1_;D<!-YZ`>~!,/&9!srV!1`Q$!1vh4!,/I+S?!1u11!#@46!#N?:!s+$!+5v,3Hi3Z4__x8!s4$Z!s@$^!#75>!+4o'3Q1PQ<gf4!#8P+S?7Q51!#JU'!sO/4gQ1mf8!-i?$!sV,8Q1lf:Q1{f2!35c&?9Q>s!,13+?:!#>f4f9O2f4O2S?!,D\+!#Ax$6!,0=%S?!+5y%!'gw%6O!+6A&:!#?j$?=Q?=!'gn$:!sB+9!+X$,!s+5S?>!sA;!s++!'g[M3!2Y|$^f0Q>r!#<S%!2Tm$!s3&!2OY%??Q>u!#<d%!s9'@!s6&!2UE%?Ap!#Km'Q>qf3f9f;f<f@p!$t4&Rp!$7%&\OB!#Ey,!+5m-!+5a@!1v+=!#Fc8O3O6!#Nh-!$2}$!#Nh9J!#Nh$!#vA$fnfjffQ>!#N^&bf^!$'j+p!#NYNp+03e!$]@&OOf6Q7dp+03_!#N_%L!#N_2XO5Q!-Ve14@p!-^N%!$:g+1Bp+03M!3|-$9C!#Qc%!sJ%!-Lh'3!-Lh&!,tV&!#Oy$1N!sM$!-N%,!sO-O2!sx0!sQ$\!sx,[!sx6N!sx&\!sx/!sO-!#SR'O!#gG%!/8A$!#hi+41Q6uO!-1D-?BO4!-PL&p!-aH%3^!tU,]!tU6Q!tU&_!tU/^!sO+g03;!vg$!-DG%3!3lO%?CQ6uQ!,uq&3d!sI%!s<$p!&MQ%!&Na$!s@&!'sS$63Q63O2S?!#5?$0S?Eg03<YS?!wx$Ep!#Hi$!,4\-!#mg/!st$2Wp!/@L%2;f7O9Q?CQ1PQ?CQ70O2S?G!#Lg%a!|s&!-Q`+3aO2S?I!#N/2c!#N/5S?J!sm&c!#I0$?K!sm,c!#d,4e!#d,6?L!sj&!#KO%?M!sj,b!#ro4d!#d&6?NQ1!-aCb6?!#:5&!#ro@?!$my$If0!,pc%!xX$P!#ro'?Q!#Xv$e!#ro<!+/G+?CQ6{!1=V$?RO2S?S!yX,!vo$T!#Rf%!sQ$1RQ1dO1S?!sA$VQ!sD$!+/P??SQ?!+X{bQ?!s%$!#jm$?CO2Q?RQ?U!#kZQ41Q?!+Y/&?UO2O<OBQ?TQ?!,,5&?TO2O<Q?HQ?JQ?KQ?LQ?MQ!xHa!'~y%?!#Z?%!vV%WO3S?X!,vDMQ!v{&PQ?P!sj&Y!,vB,!x]DO4Q1IQ?G!uY$!3o3/!{]&!yX$Z!$'R-Q?Z!}_$O2O2Q?D!~u+Q63f0!,vY,f0O1S?[Q?[!,s=,2!s-$1!,/E'aQ4AQ?DO1eS?\pB!,vy19G!#30&3`!#5\+_!#53%S?]!xn$Uf1!wa91!-[h~!-[h2>O3S?^!#^D&?_!,:PI?`!tx&!-[n0z!#3N/!,:I+?a!xA&p!$66&UO!-ndA3`!|$$e!vB<1!-[|~!{4%!-[MX?b!tp,!-[M'!2/s$!zU$c!{X$Q!-[F??df!+Hd%3cO1!vT+!$P:$!-[F=1IQ?!-PP%3`Q?]O2!va9!,5M_!#My$?W!yL+e!,5=;!#9^$!~@%f!#ct&S?g!u16?feO9!'s|%=i3[3WF!$3z$[f1f0O2!,}\/!s/&!sa$|!#@B+M!$&G'1zO2Q?BO4g03>7!#@Y'3NO2S?hp!$Jg%!$EX%fpfl!$@E$!$@2+p!$PuNp+03g!$pw0a!#BK$!#rJ7!{#,!/-e3!36Q5!#\z2!#\n%!1\d'd!/=m%O!+<?C!#xCD!+TwE!+TUN46!#xIZ!vE0!/:c&!,G?%3xf4O2Q3y!#Nl%4!#x,T!#q/%p!$CC&c!wy'!#x&,Up+03W!/&l=!+Qh&3]O2e!xX&7MQ7PQ7QQ7R!#D>+UO2Q?I!#CB2c!#j[<`!$7,1!x~$PQ>y!sR0!1W{:!20n,!+[g~!+[gN!+[Ef!2+>P!1TI+!+?ti!w/7!+ZX&6nQ6oQ!2'#$6q!1]S0!s+A!#UXC!#8V'b!#8V$!zh$ep!#l}$!+=y'4H!$oA$dp!&'I&Ip!%/k&!z'$!$>M%<!{3,!+Z2D{!$81'1fO2!uL$ef0OR!1C[&VQ1iQ!1R{+3?KS?iO2S?!s9&Q?hO2S?k!#6g2!#|C+]O2S?lQ7g!$CI/!4Fu$O!4X<-tO1S?mO2S?n!t&'UO2S?o!s_3}!s_2!#y4'|!#xJ'2S?p!#82ig03@`S?qp+01NOSO2!#WP+!um6!u`0}O2S?r!#9jjOOf8!#WS%a!#WS%N!$Rr/1i!#YA8!#>i&!$Ru$S?s!#Wi&4?frfnfjQ>4Q7gQ?r!$^E$!#YP&p!$Y|D!u'2!$lt&OOf:!ty&c!ty&P!$Rx,?tf0O3S?u!1Q9%!t~8a!t~+vp+04A!u'$fsfof!0d,+3`O2S?w!u3&g!$'=-p!$\6I!u8,!$l[&OOf;!u3&d!u3&Q!u3,Q!1Q[+!|&'!{r+!#Ka&!#?h$xO2S?!$gc'4Aftfpf!%QY,a!$,D$!{Q&CO2Q?nQ!{T2a!{T'?p!yW%p!$^bN!uR$!${,0eQ!{0%R!+7h%!$0g$!1OD;?u!uc6!wW6!wJ%!z,1!~?&!uK5`!uK-!wrb!%$-$d!uK&QOSO2S?zf!1Li1!+H'-p!/,+$S?!%=h-!$WQ'!u\/!|5;!uA%>5!uR2>6!uH%!|Ib!%=:$c!uH&P!uH%|O4S?}!u#7!$[`~!$[`W!&if+3oO2S?~p+04!xP$!&if+4Jp!$\20nO!$[`7A!wH,p!#6g'p!#g;'p!$\'0!$[`/4!&ic:4!&ic94!&ic5!x#&!$[`-R!s8$Q1!#W40!&ic$S@0!$[`2!&if54!&if23!&if~!&ifPS@1!+HS3!|&1?tO2S@2O4Q?{Q?}Q?}Q!1J41!sV'@2Q?|p!$[9%!1J7+p+01]!+G5+p!/'E$!+G8-4!#f/$!#:j>c!#6a$@3!$n2/ufqfmQ>8!#8]%i!$t>$!$fj$p!$mwT!$tg%OOf=!#8]%f!#8]%S!#m:-!+G,,5f!1JMA4D!t}$Q?zf0O5S@4!#]$&!sS$!+En+?}Q@1Q1CQ@!-N@&?x!z2'!$^g&Sp+03d!-N6:4FO!-L]'3dO!-N6/3d!-N6+!-Mi&!tO$!-Md+!#]s'cQ?x!t0:E!t0-cO2S@5!t30c!-Mg$?xO2S@!/S9'P!u@$UO!-Mg%@!/nr$AQ1W!s?,XO3S@8O2S@9O2S@:O2f9Q8rQ@5Q@:p+03X!s4$6Q@9!#XE5:bQ!-I<%!#rK$gp+0!$Dp$!#OI9@6e!sv$7Q@8!sv7dQ!-G$%!sv%XO!-G$<@7eQ4b!u@+!-G$'@3!$7&-!s5$!$7$&!s3,!$:4-!s;&!-Fs73d!{d&;!#id$@<O2Q1{Q@<!#P{/Q4oQ!sI&!-Fs73e!sm&=!sm&>!#QD$@>!,Tk2Q!sI&!-Fs43f!sj&?!x%,!s]'yQ!s<'!-Fs33g!s]&!5&G%@@!s],_Q!s<'!sW/h!sW$!s>+!$9Z$g!$<e4h!$<e2h!$<e0!s5'!$9W1!s=%!,_J43!3Nj%@AO2S@B!w+$A!#pY/!,X[$!sN&!-Fp43!3Nb%@C!v{&C!,Xh5!sK&!,_++??!,X^3!#}~%!,_P13!3NT%@D!s3$!vd-!sC,!sS,!3NT%@E!va,o!$==340!$==140!$==/!s5+!va1!s=&!,_`44!#j0%@F!zd&F!#ui/!v^%4!,gp7p!#=]$!sd$!3NM%@G!v^6!sK&!,_m14!,gk%!vh34!,h'2!t7%!+wH$!s0$!ve1!s@&!sP,!,h8&!vb&47!~K1p!%MA$!$BQ/48!~O,!s5/!vb28!~S7p!$q7$!}Y$H!vb&H!~H3!sK,!-Ff44:!sd&!4El%@I!vb7:!~A4p!$yr$U!vb7;!~84p!%Cf$!,`+$4<!vb2<!~1-p!%+?$!s6&!,`+4:xQ:yQ;4Q!-9f/4C!-9f,44!-9f~!-9f~!-9fA?y!#<>$5O6Q!-9V+4Ep!$%:$!~h$cO5S@JeQ@Jp!'Pv%1SQ?EQ!$$w$F!sI$Q!$$w=ep!'y2%1Sp+02<f8O9!x`$^Q!#u?-30O4!-97$!#?T'bQ1fO4!$/43Gp!0CC%!%%[+!#r=$T!$/41!sJ%!#v,+a!$+c5T!$+c%b!$+c-a!$/4:U!ud&J!#_#+!sx4U!sx&c!sx/b!$,]-B0S@!#@f+Ip+!1Fa'Q@?O2S@L!#;y'!#I^$MQ?UO6!$/6-W!sE&!tW'd!tW6X!tW&f!tW/e!sO,!-=p'?!}e$N!}~$!wG'!$yL&!/\8$S@OQ?UO4S@P!-=f,4MQ!s>+Q!~>+1!,4&$!$_y+?UO2O2S@R!/{t04NO2S@S!$qQ-!s8$T!$|p5k!#Z;&@!ty$VQ!,<b&3j!tn&Wf1O2S@X!4+Q-30S@Y!v-,YQ>=!t|&ZO2Q@NQ8rQ@PQ@Qg03C!sL'Z!ul&f!uR%f6!#j^%!$P=%@[!#ja+iO2S@\!$0R2k!#9g/!s+%S@]!sm&!-`#$S@^!sm,kO2S@_!#l92m!#6r/!sm'!--`%!#=~'!--`+3jO2S@b!$0X+@D!sc3cQ?OQ!$-x&m!$-x=@[Q@]Q@^Q@`Q@aQ@!~>$!$'eZ!#{>$6L!$'LN?YQ:H!u5$!$'A'!t~>O9g03DPQ1!,AC%!s/-l!4pw3p+04OO!18}&!$#N$!w_&!y_$dO2S@e!#J[%@d!|'&fQ:BO2O2O2i3\1!27z$\!#R#%A!$y\$!tL0B!s%$!tL$1[!/uM&Bf1!#MV$]!tX5!tA%@f!,+]%1Q1^!-07&!#A5$!#MK&\O2i3]1f!s3$]S@gO2S@h!,bb&!#~W$!#MN/MO!0-6%1mO2Q@OO!$3r&!}r%2S@i!sX$OQ1R!$c1$!$-O$!su%27!sY+@iQ1M!sC%S@jO2Q8vQ@hQ@jg03DjS@kQ1AQ@gp+03hQ@k!u{;!|H$!u~$@T!wL'!|o%@W!tj,W!$$`$!v+$!}5&!v/;p+03gQ8r!t66!#iH$!w91MO2S@l!tH/h!uY0!t@'h!#60%g!tC0p+03Z!|/9!s%%!$+oT!$53E39!4D_$@mQ2sQ!4AkK!$18,!$Uj9?_!tMG?^Q?W!,6P$!4@w1!#uTL!v@,1IQ3w!{N&0!37J,Q4Z!}J&2!/'P$!}G%n!y',n!y'-f2!,5U$!w^'!#5@,!#uZ4!#uH'k!#uH$!#dA+!yT$]O5!#3b;!#Ag$3!/'T$!-Og$rQ@YQ@Z!{U$RQ3}p+04NQ@Vp!#pW'Q@!#us$!#7T+_O2Q@b!#8z+?AO!#}<6!-q7&!#7{&l!$B>4n!#8g5!#9S+!~B$_!#8T,E!sP2!wM,AQ4!,B89e!,A~13dO!4Mgw3!,=;0!zIB}Q34!$2A+!$WLbrQ2sQ=6!|XK!4Lt`@!0BH,!~0&5Q=6!4Lt&@o!~/l!$<XK?^!3CL$@p!wDH@pQ34Q!tw+O!4LUm6S!$Y4$!#DV$Q3CQ!4L;$67!~H&3!$XK$!#3'$8p!#3'%5Q!,@s'z!3,r%@qO!#Qg$q!s`&5!3uR$!#3&8!$%pI!#3B'lO1!%lz$!%qc%4p!&br&Op!$7c%3^!#P7/!#3P0!-_8$~!#L[$!$Bp%Yp!#\G$!#I>&f!#Hm%!#F%$!/ya&!$oE%S@r!~x,hO2S@s!#ES2!4Ig7@t!#46+UO2S@uQ@b!#3]2!4If7@v!#F|+mO2S@wQ@\!#3c+?!2nI1S@xQ?`Q!$B9&!#sz+\!#d>>rQ@tQ@uQ@vQ@wQ@xQ?bQ!$?S,j!#7Y$k!sx+[!$?S=!ss6!$=o5O9O4!#7u&p!$=fH!#No,!#Q6$!#No&;O2Q>9Q?UO6p,3MSCp!%Pi'!#}@+@=O2S@y!#Sb&4Dfwfsf!1SW+3dO2S@z!#zs2d!#;I%{O2S@|!#zy5d!#rN%S@}Q?p!$#r$p!%QKDp!#nC0!%mO0h!#Q{$@{Q?!'29$>Q?!xj$~p!#hb&!%XK$Q3=Q1:Q@|O!,W:$:Q?n!s1,oO!0I2%3d!z{%A0!z{,d!$~&4f!zx7A1!,nI/!{s+UO2SA2Q@s!{+3j!{+7A!/NM%!#f@%SA!/NM+3g!$:e$@B!sX15!,oQ~!,oQ~!,oQ~!,oQd!#>LE!$Z@+!$<@@!3cx$!,o{x!xe6!,ox=!z>&Pf8!}e%A!0WO%A6!,p3}!#5u'i!#5u$jp!#5u&m!#Oc-!+sS$!#6;$Hp!&M$&Zp!$g1&!$U]$p!$E@&b!,p0S!#E;${!#MU%{!,p+'A0QA1Q;\Q;^Q;_Q;`QA2QA3QA4Q!|k%!-^#E!#Kz:!%DrA?WQ34Q!-^-'!#Vq<Q1lQ?fQ1{Q?U!-c?$2SA7!%4o-!uyDA7!#wR$!0Y/$Ff2Oc!%dU&!#|t+!#8\%1!$1d,!#8Z5!#8M$!#85'!#7xn!$1T%U!,Ii&;!ti3!t`2!tZ%!tEUQ@|p!#S|&f!#98$!#d@%@!$,W%0Q@Mg03EDQ1?Q@~Q9WQ?UO1O3SA8!#=$%3!,V^35O2SA9!u,/I!u2$!u,$Lp!$'I,!#<=&eO2SA:!u:&8!u?P!#=H&MO2SA;p!#O9&gQ@M!uE&V!uE/!#z6&!~X%<Q!u=/SA=!xu/!u'&!$5Z~!$5ZXV!vW+4!w1$>p+04Up+04T!$5Z+Pp+04!&_b+44O!$5Z7Gp!wU+p!$,W'p!$?;'p!$5x0!$5Z08!$5Z:X!$5Z97!$5Z5!xR%!$5Z-X!s8$!#K3%1!$+^%4!3s\$SA?!$5Z145!$5Z57!$5Z144!$5Z~!$5ZPA@!$5Z4!z%'!#3x-!|7-fxftfpQ!|0$QA;!#E/5e!$A&,\fXf!s|$!|WQ!&?X+!|S$!#42%V!#42%A9QA=QA=f!,Vu,6!,Vu,!$482!u4$K!uH0!t~/i!#m7%!us,f{fwfsQ><!$A:,=!$A:2>!uX%_f[fWp!$=:5!ugA!&61+p+03l!uX&Y!,Vk16f!,VkA!$?E&!#JL+@!u?%!|Z%!#5++fO2!#5%%!%t,Kp+!&fP'QA<!#>K$jp+03hQA<!#4~%W!#4~4!+HV$!#4{,f0OKSAA!$8N9A=QA@Q1CQAA!,W>,4K!uS$!#5G0lQ=E!x'3!+D3&SABp!$BL5i!um+!$A~7p!u|;!vl'!#A:%m!,IE64!+fe&ABO2SA!x7$kp+01Z!,/T74MO2Q@lQAC!#j\$!sP'7!#:}+O!vT$!~r,!,W>Q?jQ@U!v[/!u|'j!u|+=!v%P!u|'!+y3%n!u|8!#cD&lp+01[!uq-@SQ@TQ@V!#kW$!sD'!ue-W!ue6SA!#H4$!,Vy2!}{'!,Vy?AD!sX/M!s]$!,VyE!sP'!#<L~!#<LXZ!#;z+9!~6%Yp+04X!#<I+!u6$!,oy+48!#<I8!y$%p!#58'p!#<]?!#<I0<!#<I:\!#<I9;!#<I5!z$%!#<I-\!s8$!#<I29!#_x$!#<F19!#<F5;!#<F28!&34~!&34U!,Vy6!#4l1!+@6&SA!wI$!zF'!}n'l!}n+!$O{Fp!&;D,!t2-l!#@;%!2R'$40!}{8P!#4y&EO2SAGp!#c0%1]!#4y8PO!%~n/PO2QAGQAF!~F&]!~F0AF!~F6!}5/!$S9$!,WS>!vU2n!vU+!{/$Np+04!+-b,m!vU+!$SWKp!$:{$!wa0!vU%I!vU%1!,Wh64!+m}&AHO2SAJp!#L<%1^!vU9Q!vU1QO2QAJQAI!vU&^!vU1I!vUB!#G|%!,W{<4Q!sM$!#5-~!#5-Y!,O\+4=!v~%]p+04\!#5-+Xp+04!&_Y+!&,x$!#5-4!yQ%p!|J+p!#5B?!#5-0@!#5-:`!#5-9?!#5-5!yn%!#5--`!s8$!#5-2=!#5-7=!#5-5?!#5-2<!#5-~!#5-U!}Q?4!+>&&SA!wM$!zb&?~!}G&!#O07p!}Q;!#?f&0!y:%3!,Wy64S!}:'KO2SA!xp$1p+01`!}:9S!}:1SO2QALQ@0!}:&`!#@100!}:8!ux@1!ux+!zQ$!}:'!{/'0!#4K'!#R9<p!v/6!w+2!#4K$!&63$44!,XI64!$:k&AMO2SA!|8$2p+01a!v79T!v71TO2QAOQAN!v7&a!#4K0N!v74!#4#-!w_&!,X\<!#Uy%!#4I~!#4IYb!wq,!1s4$4ap!~r$!#4I'\p+04!&^G+4@!#4I8Sp!$dr%!xq&p!#4]?!#4I0D!#4I:d!#4I9C!#4I5!yq%!#4I-d!s8$!#4I2A!#4I7A!#4I5C!#4I2@!#4I~!#4IQ!#iv$f0!}O<!+;n&SA!s5$!wf%!x5,2!}O+!#\lFp!}Y+!t20!%>3$SAQ!yQ%6!,Xq64V!}O'PO2SA!y9$4p+01c!}O9V!}O1VO2QARQAQ!}O&c!}O1Q!}O-!u~94!u~+!uy$!}b&!u~+3!u~+!#_qKp+!&W^'!w2+!u~%T!u~%7!,YA64W!u~'SO2SA!~p$5p+01d!,YD74W!u~1WO2QAUQAT!u~&df1!u~+1QAT!u~+!#3}-!#?=%!,YT<!#Mw%!#4G~!#4GYf!wi,!/b^$4ep!~p$!#4G'`p+04_!sM,D!#4G8Wp+04Vp!#7''p!#4[?!#4G0H!#4G:h!#4G9G!#4G5!yn%!#4G-h!s8$!#4G2E!#4G7E!#4G5G!#4G2D!#4G~!#4GZ!}A5!+9t,!wX&QA!3+_%!#TRBp!}>1!s}&A!+#A$49!,Yf64Z!$R=44!002$!~n%!tQ$8p!1pc$!}97Z!}91ZO2QAV!uB+!~Q%!#[3&gf4!}F+4QA!#[3+!tc2[!tc68!tc-!}i$9p+01h!,Z174!-7R0!s5$AX!uT+!tc%Y!tc&hf5!tc+5QAY!tc&!~_/!#=u%!,ZN<!#Kr%!#3%~!#3%Yj!~Z,!#Qm%ip!}R$!#3%'dp+04!39p+4H!#3%8[p+04Zp!#5e'p!#3=?!#3%0L!#3%:l!#3%9K!#3%5!#N}$!#3%-l!s8$!#3%2I!xN&Z!#3+2I!#3+5K!#3+2H!#3+~!#3+[!|%,]!|%6:!|%+p!#J:%1j!,ZT44^!,ZT5p+01k!,ZW14<!t26!+,Q&!$bd$O!,;w44_!}&1_!,3U64!+&c&O2!s~+!wt%[!}D&lf!0Sa+9QA[!}D6!#:r%!,Zj<!#Hm%!}D~!}D[n!|u,M!wt%mp!{m$!}D+hp+04!&AK+4L!}D9_p+04^p!#4$'p!}X@!}D1P!}D:50!}D:O!}D6!#Kx$!}D-5!t&$M!}D3M!#=G7M!}A6O!}A3L!}A~!}AY!#Jn+!#[`-!,Zj%!,Z`1n!,Z`14?!{u6>!|d6!,Z`1o!,Z`14@!sn6?!sn0!}R5c!}R1c!}R8@!}R3!+<X$SA\!}R%20f=!}R+=QA\!}R6!#9C%!,Zp<!#Ex%!}R~!}RZ52!}',!#Ni$51!{{%!}R+lp+04!%Ge+!#ii$!}R5cp+0!${b$!#46$p!}f@!}R1T!}R;4!}R:S!}R6!#I'$!}R/4!s8$!}R3Q!}R8Q!}R6S!}R3P!}R~!}Rb!,Zf022!,Zf14C!{a6B!|N4!sf+3!,Zf14D!sf6C!sf-!}45g!}41g!}48D!}43!+8E$SA]!}4&4fA!}4+AQA]!}46!#93%!,Zv<!#D'%!}4~!}4[6!|e,!%%{$55!{]%!}4'!#9V$!$QZ+!#b{$!}45gp+04fp!#3p'p!}H@!}41X!}4;8!}4:W!}46!#G6$!}4/8!s8$!}43U!}48U!}46W!}43T!#;`~!#;`a!|F'5!,Zv14G!{[6F!|F@j!|F1j!|F8G!|F3!3K>$SA^!|F&7fD!|F+DQA^!|F+!t=3k!t=1k!t=8H!t=3!+4p$SA_!t=&8fE!t=+EQA_!t=$!}9/!#9<%!,[H<!#DB%!}[~!}[[:!}4,Y!}[%9!|+%!}[+4p+05!2wb+4X!}[9k!x>$p!#4?'p!}o@!}[1\!}[;<!}[:[!}[6!#GM$!}[/<!s8$!}[3Y!}[8Y!}[6[!}[3X!#PX~!#PX[!{X0!-&J04!-&J74!-&J,AZ!{K&:fG!{K+H!sN+1!$=;&!{3/op+04nQ!,[U~!,[U[!%R}%!#_h1\!#_h+!y+$5;!,[K14[!%bZ-!s[%!'WN$O2f!+vy24np!~1+p!{aE!{R'!'<q$dQ?jO1SA!#RQ&ffY!'m-N!s-$!,&?[!s-&!,N^,!s-$!,ZO&!,ZE/!#GR%!#4b~!#4bY>!w},]O2SAap+05=!#36$!#4e'8p+05!2vs+4\!#4e8o!x>P!#4e0!7:f:5@!#4e9_!#4e5!#J`$!#4e-@!s8$!#4e2!%r~$SAb!#4h2]!#4h5_!#4h2!7;%~!7;%S!,ZH~!,ZHW!#341^!#34,>!yr$!#34%Aa!#3&+Ab!~x6!#FP%p!yjJ!~x0!~p%aQ!,ZP~!,ZP~!,ZPw!w`2_!w`-?!we$!,ZP14^!#7n4^!#7n:!#58%!wyK!wt6bQ!,Zb~!,ZbK!,ZX/!#M|%!#7^~!#7^Y!'L$+4aO2SAcp+05A!#6/$!#7^'!#=5$!sP,`O2SAd!#7a553p+052!x6K!#7a0!7AO:5D!#7a9c!#7a5!#Q5$!#7a-D!s8$!#7a2!&T5%Ae!#7a2a!#7a5c!#7a2`!'oZ~!'oZd!yd~!yd1!ya$e!~v9a!~v-!yg&!,Z[$Ad!~l3`!~l<!yfY!~l-dQ!,Zm~!,Zm~!,Zmf!wY2b!wY-B!w^$!,Zm%Ac!#<3,e!wO74!wTP!wO6eQ!,Zu~!,ZuP!#SV%!#75~!#75Y!$fv+4!4e\$5Ep+05D!#72+@p+05!,D|+4dO2SAf!#7267p+056p!#9t'!x0A!#720!7H6:5H!#729g!#725!#N%$!#72-H!xx%!#721e!#UT7e!#7/5g!#7/2d!#7/~!#7/~!#7/b!~K-h!~K9d!~K-Dp+05C!,Zu14c!#Bv4c!#70;!y_Lp+04m!~_6gQ!,[/~!,[/~!,[/U!wR2e!wR-!~/&!,[/$Af!wH3d!wH<!~-Y!wH-hQ!,[A~!,[AH!#Uj%!#6y~!#6yY!$q++4iO2SAgp+05Ip+05!2I%+!|W&!sP,!2I%85;p+05!sW$!#9`$p!x,@!#6y0!2I%:5!2I%94!2I%5!#M9%!#6y-L!s8$!#6y2!%ko%Ah!#6|2!2I+54!2I+24h!#6|~!#6|~!#6|Y!~G-k!~G9g!~G-Gp+05F!,[D14f!#6s4f!~Q<!yTGp!$%y+!~Q5jQ!,[V~!,[V~!,[VD!wA2h!wA-H!wF$!,[V14g!wA5g!wA'!,[h2!}tM!wF$!wA6kQ!,[h~!,[h@!#N/%!#6d~!#6dYN!wU,mO2SAip+05Mp+05L!#6d+!x,%!sP,lO2SAj!#6g6!#\_$p!#9N'p!#6{?!#6g/50!#6g:P!#6g9o!#6g5!#@}$!#6g-!yn$m!#6g2!$tC&k!#6g2m!#6g5o!#6g2l!#6g~!#6g~!#6gP!~C-n!~C9!-O`,5Jp+05I!,[k%Ag!#Qx,hO2!,[s3!y2Cp!~91!~/6mQ!,[s~!,[s~!,[s3!vt2k!vt-K!vy$!,[s14j!#694j!#69&!,\,2!}AH!w5,!w06nQ!,\,~!,\,8!#Hf%!#61~!#61Y!$i`+51!wj%Qp+05P!#6-+Lp+05!,9Z+50O2SA!-AP65Cp!#[A'p!#VK'p!#6B:!#6-04!#6-:T!#6-853!#6-4!#;u%!#6--!#zv$!#6-151!#Uj651!#6'4!t4$!#6'-50!#6'~!#6'~!#6'G!~+-q!~+9!-Lq,!#<H&!,\,$Aj!}z3l!}z'!,\?2!#<GY!}z,50Q!,\?~!,\?~!vm2n!vm-N!vr$!,\?%Ai!#9i,kO2!,\G3!|mC!vh2!vc61Q!,\G~Q!,\=/!#RJ%!#5W~!#5WY!%Vh+55O2SAmp+05Up+05!%Vh+5!~~$!%Vh+5!%Vh8!#NS%p!#8>'p!#5k?!#5W0!%Vh:5!%Vh95!%Vh5!#;@%!#5W-X!s8$!#5W2!%Vh&n!#5Z2!%Vh55!%Vh254!#5Z~!#5Z~!#5Z>!}b-t!}b85!-K6,!y#&!,\@14o!#@W4o!#5[&!,\R2!#;oLp+059!}v63Q!,\R~!,\Rm!vf21!vf-!#?S%!,\R$A!'$r250!v\'!,\d2!#?RY!v\-4Q!,\dw!,\Z/!#;h%!#5L~!#5LY!%Oh+59O2SAop+05Yp+05!%Ok+!#As$!%+1+58O2SA!-/r6!#IN%p!#86'p!#5c?!#5O0!%On:5!%On95!%On5!|3&!#5O-\!s8$!#5O2!%On$SAq!#5O2!%Oq55!%Oq258!#5O~!#5O~!#5O5!}^-w!}^9!-Iw,5Sp+05R!,\]152!#5F35!'Ke&!,\o3!#;YGp!$Bv+!}h56Q!,\o~!,\o\!vU24!vU-!|P%!,\o153!vU53!vU'!,]%2!#?5Lp+05=!vU67Q!,]%o!,\w/!#7f%!#57~!#57Y!%Oq+5=!wR%]p+05!%Oq+!#AP$!%Oq+5<O2SAr!#546Op!#Hl'p!#Ro'p!#5H:!#540!%Ot:5!%Ot95!%Ot5!xJ&!#54-!xH$!%Ot25!%Ot75!%Ot55!%Ot25<!#51~!#51~!#51+!}Q-z!}Q9!%5n,5Vp+05U!,\w%Am!#N+,nO2!,]#3!#:qBp!}G1!}=69Q!,]#~!,]#K!v027!v0-W!v5$!,]#156!#4[46!#4[&!,]92!#><Gp!$<a+!vD5:Q!,]9g!,]//!#O4%!#4S~!#4SY!%O{+5AO2SAsp+05ap!~|$!#4V'\p+05!%O~+5!%O~8!#=8%p!#7:'p!#4g?!#4S0!%O~:5!%O~95!%O~5!xG&!#4S-d!s8$!#4S2!6x3%At!#4V2!%P%55!%P%25@!#4V~!#4V~!}C/}!}C9!-G=,!#HZ&!,]2$Ap!}938!}9'!,]D2!#HYY!}9-<Q!,]D~!,]D:!v%2:!v%-Z!v-$!,]D%Ao!#7P,qO2!,]L3!#=5B!u|2!uw6=Q!,]L_!,]?/!x6&!#4&~!#4&Y!%O^+5EO2SAup+05ep!~S$!#4&'!v-$!%Oa+5DO2SA!-,D6!#93%p!#6l'p!#4A?!#4,0!%Od:5!%Od95!%Od5!xG&!#4,-h!s8$!#4,2!%Od$SAw!#4,2!%Og55!%Og25D!#4,~!#4,v!|y,p!,]B,!||2!-Em,!#9e%!,]B15;!#>D4;!#41&!,]T2!#GQLp+05E!}86?Q!,]T~!,]T+!u}2=!u}-!#JL%!,]T$Ar!us3<!us'!,]f2!#JKR5!us4@Q!,]fW!,]Y/!u5&!#3}~!#3}Yj!yj,I!w0%ip!~H$!#3z'dp+05!%PZ+5HO2SA!-+O65[p!#8l'p!#O7'p!#46:!#3z0!%P]:5!%P]95!%P]5!xA&!#3z-l!s8$!#3z2I!#NV7!%PZ55!%PZ25H!#3w~!#3wm!|o1D!|o9!-DL,5_p+05^!,]Y15>!#3n4>!|y'!,]k2!#FgGp!$GN+7!|y4BQ!,]kw!ul2@!ul-!#<?$!,]k15?!ul5?!ul'!,]}2!#IZLp+05I!,]}/!ul%CQ!,]}O!,]p/!#Kd%!#3_~!#3_Y!%Ru+5MO2SA!}E$mp!~0$!#3b'hp+05g!sP,!%Rx8!zZ&p!#6F'p!#3s?!#3_0!%Rx:6!%Rx95!%Rx5!x>&!#3_,6!t&$!%Rx25!%Rx$SAz!#3b2!%R{55!%R{25L!#3b~!#3bd!|k1G!|k9!-C5,5bp+05a!,]s%As!#JG,tO2!,]{3!#EzBp!|a1!,]{/!|W%E!,]{j!uJ2!5-W,5c!uO$!,]{15B!#374B!#37&!,^52!#H_Gp!$1E+!,^5-!u^%F!,^5K!,^$/!#Jl%!#32~!#32X6!%TU+5QO2SA{p+061!}[%!#32'lp+05!%TX+5PO2SA|!#356!wj%p!#5t'p!#3I?!#350!%T[:6!%T[95!%T[5!xA&!#35-4!s8$!#352!%T[$SA}!#352!%T^55!%T^25P!#35~!#35[!|`1J!|`9!-An,!#RB&!,^$$Av!|V3D!|V'!,^:2!#RAR!,^:-!|V%H!,^:Y!uC2!5%3,5f!uH$!,^:%Au!#5I,wO2!,^B3!#GIB!u>2!,^B/!u9%I!,^BC!,^5/!#IS%!~a~!~a[!%V&+5!%V&$65!}+%!~^'!#<`$!%V&+5!%V&85gp!wM+p!#L+'p!~o;!~[1!%V&:6!%V&95!%V&5!x8&!~[/8!s8$!~[3!%V&$SA~!~[3!%V,$SB0!~^1!%V025T!~^~!~^W!|8-M!|89!-@B,!#D%%!,^515G!#<74G!~_'!,^G2!#PyLp+05Q!,^G/!|L%K!,^GC!u72I!u7-!#S-%!,^G$Ax!u,3H!u,'!,^Y2!#S,R!,^Y-!u,%L!,^Y5B!4x8$!~H,!#H9$!,^Y3!,^L/5n!sP$!~m~!~m[!%8N+5!5,s$6!~b$!5,s+!~}&!sM,!5,s8!#>t%p+05jp!w{+p!#3-:!~m1!5,s:6!5,s95!5,s5!x\&!~m/!s=$!5,s25!5,s75!5,s55!5,s25!5,s~!5,sRi3^4Hc4!,^C$^i3_3ms!&lO$_!z7/!#CS&VQ1iQB1!xQ$!,^C>5!%WX$SB!uU$!vZ$H!w;%1Ip+05L!,^C/B2p+04]!,^C25KQB2!,^C<5!-@|$SB3!t2'!%YP/5oO!%YP-5oO2!wm+!-ah$SB4!%YB$3<p!,^P1B3p+04^!,^P25n!sz1nO2QB3!ui+1zO2!sx&;p!,^Z'EcSB!{B$o!up$!y_3L!tZ&6f0O2SB7!ye'QB6!'F>%O2SB8!wy$!'N&$lQ!sL,!sh&!z30SB9!uK,g03G@!tL/!sY&3NO2Q!uw2!,`-&5K!'D`$1!':q%5K!'<K35M!'<K5!sd&M!'Q$05MO2SB:!'<F15O!'Q';5L!'xE%!sg'L!+l=35N!'zb/!sd&!'b1@!,_Y$!+~W<Q!,_9%5P!'aN>Q1AQB8!u`,_O2SB;QB:!v?3O!'?d6B!2y_%!ut&SB=!u\,OO2SB>!vE3Q!'?e6B?!sm&N!vH2!{v$@!vK3P!vK:!+eZW!'<vV!'<I$!,Tb+BA!'=NA9Q34Q?X!sV+B!'R#,!tO:!szI!86Y-!'=gG!vF&!}h%?P!,S[+?!0t4'1IQ?cf!}]$CQ1{!'\Z$!$cT&SB!'jS-!'<s'f0!#;6$Qf4O!'L7;!tP$!+Eb$0O8!#jA%!}~&!~B/O5Q!,f=&3=p!,f=+5!5<c%BE!,db14>O!,db/5!5<f15!5<f15!5<f5SBFp!5$N$!,f=/5!-Dr$SBG!,f=1BG!,f=74?!tY2!tI3i!s62oO!,f=:BHO2!,f=75O!tb&I!,ak$BJQ>!s6$KQ24Q!,f&562!,f&:6!xA$L!,f&'!s1&!s$%!,f&%BJQ!,cy'BIQ>SO2SBMO2SBN!yG%!sG2!,dk'BOQ>WQBJQBN!sk4XO2SBP!,dV$BJ!,dVH>ZQBMQBP!+wobBIQB!2`n%QBI!,dK'!,cb/BQQBO!#53+_O2SBRQB>!#5m2Q!#5m7S!s`&!#5D$SBT!#5%+Q!'c635S!#5j7U!sj&!#5D$SBV!sj,PO2SBW!#5m2R!#5m5SBXQ>fQ!,]n%!#IJ%!,]n$5Tf4p!$fO&Cp+05F!+de<p!,]g$BKeO3Q!v:%BRQBSQBTQBUQBVQBX!2$^M7TQ!7;E5!,HN=5q!4r62g!,Gn3=5f7!sJ-!94[~!94[$!'c,$h!3G+$!5$g/!8Jwi6`!,HD&pO2O3SBY!t5$2!'d:I!#96@!7o<$`!srh!7o9,BYQ!9Xrj!2$F-=6Q3mO3!7Lx+h!u{m!'iZK!srA2!sr9!8NZQ~QBB!89Q0O!2RBe!2&h0!}`?!#9^$3zf1!2%e+3HQ!9Y-$IQ3f!s;$=9!'U7-f?Q!8^<$PQ!7@%$!#JW$!#9<%!89DK!s+/!'U5Cp!2&83f!8L'+5!-mV$SBZQ9!2xo%98!+/9'5!-Cu$SB[!#:J%!'V#$5QO1p!#ZN&Tp!#^I$!'V#'67O2!#67%S!#67$0!#6<'Bp!$18&Ip+05JO@!#6FA4!#MJ0!65Y$SB\!5,g,Q1PQB\!vd+O1e!#e0%!,jR6BG!#Th+!#>u$!sK%!#Ax+!,jR3BEQBF!,jR'A`Q1!,jR-62p+06!0{X%!#\{2BIO2SB]p!#CD&n!,jU1!#I,$^!#]%+B\O2SB_!,jc3!#p/Gp!$F=+!,jc'SB`!,jf%5R!,jfF?jQ>iQ?iQB;QB<QB=QB?!,i]/BVQBXQ!,iV~!,iV9!,i;,!,h~&SBa!,i%,BbO2SBc!#JY'd!t7ABc!,i%5!,hr@!t0%eQ1{QBb!,hrYBb!,dm$Be!,hr/!s=&SBfO2SBg!~B/!#OX+_O2QB@!#B72P!#T?<P!#T?$BW!#B#2R!#T2<O!#Ph$B>!#Al2Q!#P[64b!uH+!,hR'B!,g$&!,hR$!uQ+hO2QBf!+UD0!sC$!,cg'Bg!vz$f!,hE+Q>w!t/+4bp!#4_$!+RY15TQ!+RY05T!ty&!u0&!s5%SBi!+K=2!s@$!,e51Bi!#3_$B!8zn'!,e5&5U!tI%!tV%!5&f$!+Lj-5YQ!+Lj05!5Fk&!tV&!s5%SBj!tV4Y!,h=4Bj!tV&!'nF&!tV,!597%!tV%!9}U%!+Q~,5[Q!+Q~05!-;Z&!tV&!s5%SBk!tV4[!,h=4BkO2SBl!tY$!+?6&!tY,!,pH$!,X1>!,gT,!,e_D!,dKD!,bQD!,a`[!,`rJBcQ5wQ!,`YdB!'qf+!,_`/!,]%p!s+$!,\yE?7Q?8Q?9Q!,[j'BbQ!,[Y,BeQ!,[M'!,ZZ{Bg!zp&!9\v%!s3%!,v'%Bh!z~&!s6&!s3%!sP%p!#;['QBf!,ZQ/!$q\$Dp!$3W&N!,ZQ~!,ZQ=!$/N%!#>g9!2#0$!#rF%!,ZQ%Ay!$#},zO2!,ZY3!#>OLp+05W!,ZY/?jp+05Q!,ZY=g03H`QBIp!$4V&!#@Q/!#@3lf7p!#Dz%1MOP!,0L:J4SBmO2SBnQ!#B/5!#Az$B!$t'%!8E<$Bo!tnpg03KJSBp!tv%!,/3%B`f7!vi&!#B=6!,,o3!#zE1!-pd&SBq!y8,fqfmfiQA|!#zH2P!#zH&!+r;,fMp!$5_T!$S>%OOf9!u3&!-po&O!#zH-!7X<$Bs!,-%/!u82!19x&SBt!#G3+!+~r%A{!z~-}O2!,013!$'{B!u32!,01/!u-%U!,014Q!,,|4Bn!u&0!-kE,63!u+$!,0&15RO2SBu!yi$uQBo!,0'1!$-/G!u2,!$MR0VQ!yY%Q!,,\HBs!uC6!w2<A{QBo!w'i!$<z$U!t|&!,&k$Bv!,,5B[O2SB!%$7-64!w+$!u51!{S;A|QBo!{Bi!$[Z$T!u5&O!u5%xO4SBy!tl7!$&6~!$&6W!16G+5`!zh%@p+06?!$&6+;p+06!&Zs+5_O!$&66!y<&p!$6V'p!#9\'p!$&T5!$&60c!$&6:C!$&69b!$&65!w|%!$&6-C!s8$Q1!#U10`!$&67`!$&65b!$&62_!$&6~!$&6OSBz!'v@3!{i1BrO2SB{O4QBwQByQBy!,+t2!sV'B{QBxp+05K!,+t3\!,+t0]!'u7067p!$<W$!#?P7!1\6$!t3&!,<G15S!$7=-BZO2!,UN0p!$<aNp+05]!$Y9&OOf<!#7Z%!-wu&R!#?Z-!'u;,4f!,+yA!$2q&Bvf0O5SB|!'sQ9ByQBzQ1CQB|QB!sZ$6!uZ$Q1AQ24Q?!#U0&B!'3425!/Lm+SB}O2SB~!t/$0Q1AQB}!s2%SC!zK$Up+01Q!+n@$!t-'?EQ!sC,3C!sH6!+nb<!sZ$4H!s_'!'pU$iO9f6!$#i%~!u20!#`5&1zO2SC1!-Ny-!s?&}O2SC!$0\%!sY$A~!+X7${f2Q!$?b$SC3f0!,ft/!t'/!/CN%4!sZ%4!s<,!vA&f0!s[6!&eR%!9NC$f6!s<,!s[+n!+F]&!,h$-C4QC4!,h$>f0O1QC!,h]/!sU01!sU1!wq%!#|1&!wD'!x$/O5Q!8=n$!8Q@&Q!8Q;+Q1ag03L_SC5O1Q!8Pw$!4nO'p!+ry%5T!4nG+g03N5p!,2_%5S!st,aQ!si&!,wC'5V!sN5p!&[l&e!sG,!#5}+C1!ze,C!$1l-C6!#tb%!z|+6!xc$7!#Zp%S!#UE$C8Q!#un'S!$1N4U!#wF6C9!sj&!9Kt$SC:!sj,U!#wF4W!#wF6C!5\h%!#Y}&C<!sj,T!$1W4V!#wC6C=!4n@,5W!,u@E!v#&{!:'e$C>O2SC?!~=,!uC$@O2!~^%Q!s1$!,u/?C?QBZ!2|#d!#yO$!3O++!wP$C>Q1z!,u5Q3~Q1z!#}1%1zO2O<SCAOBQC@QC@!s>&C@O2SCBO<QC8QC9QC:QC;QC<QC!sE$!+pTZ!$1K%!,tzO?P!,to2!x4?O4!{W$7!u8$!4l0/!||$!#7R/T!{T$!#560!#5\'!#56&C!$'$%!sj%Vf!s;$D!$1&&!z5%!y:%EO2SCF!ss%!sH3!#6c$G!sy%HQ>WQCDQCF!sN5!w{-zO1SCIO2SCJ!$'J$CD!$'JAf2f!3&7%!tu%KQCEQCJ!z:fV!tm%!z:+V!z:%CIQCA!$'X%1O4QCH!}g&!6's$SC!5T<+5W!#3?4Y!#3?7M!sj&!#cz%CN!sj,YO2SCO!#3B2[!#3B7P!sm&!9`z%CQ!sm,X!#3B4Z!#3B7R!3K,2!#nv3!$%|36P!+hE/!s22!,n#/!s6'7H!sM/O4O4SCS!$&+Y!9:694O6SCT!#~IA!$%=$6O2SCU!-bi+2u!,zk$CV!#oV+!#c<A!#qtVCVQ2sQCU!$'e'!u?95O6SCW!#~9-!sN96O6SCX!#}mO!982@lf!$<s&P!#38&BCf4O2f6!#cF?!96]263Q1{f!,v7%5!/QH&!#3e%[f7O2!#[|$[f4f5!:C]/!#{'5!tz$|Q4AQCCO1SCYe!s8$!#z]%O9O7!#@1%A8!#?d0!#>Q$!5/'&x!#?M&g03OTO6!#?Q2Q1PQBZ!+|V$CZQ6xp!'JL&!#?U-C6f0QCZQ1PQCZ!3C|'Q6xO2O1SC[O2SC\!#9Fp!+ly$!$C;'!#9FFf0Q?Y!#9EK!-4m+!uI%2!:k1%1SC]O2SC^Q!#>I&!sI%!3=>+C_!#>YF^QC_!$;qbCZQCZ!#=N&ZO2QC]!3;D'!#>XP!uT&!3<&-<SC`!#>Z'!#>Ot!+q|%X!34_$!-4VWY!3K1-!#>gS\!#>g1!x6$1!{Q&a!#>p-QCaQC[!#>n%!#>U,!sA$G!sX&b!#<g$c!#=l&QCbQ!y@%dO2SCe!#>\%!sF0!u5+!#>\$fQ>WQCcQCe!sN3!w}-!sY&1SCgO2SCh!#>_%c!#>_FCKQCdQCh!z6dbQCb!z6'b!z6%CgQC`!#>O-fQCLQCMQCNQCPQCQQ!#<BD!#;B[!z$FCV!,+2'!#9a+CT!#:q[CW!#:tA!#<711!-~H6!#:FpQ1IQ?Yf!;%j'lf4QBD!#:FWI!#:D+zO2SCi!$9c$!#:]$!zT$i!,-J%!{%,!#:\T!#:T5O8Q22g03Q1O6!#:T+!#RQ%22!,G5468!#S['!$l>'!$`_$E!,G51!#M\%!+zJ&5R!,Db5S!,Db$5S!,Db,!sO-!}{%!,H//5T!sx,S!,H/<5T!sx/!sO-!$k@$A!8$2-!$iE%!#h0~!#h0Y!&Lx+5f!#aI$!wI$!;5l+6Ap+06!&RH+5eO!#h078p!#bQ'p!#`''p!#pj'p!#hN0!#h00i!#h0:I!#h09h!#h05!$lP$!#h0-I!s8$!|X,!{g%f!#h07f!#h05h!#h02e!$w%~!$w%T!zP+!#O8%!zt+U!zt6W!zt&!6/,-5!6/S-Dp!,Mx$!#`1&fO2SCjQ9F!,+G%!#N+$!t3,W!,+G&!sK$!,+G&!#On%SCkQCOQ2MQBl!#NE0l!sN&!#OO$SCm!#O1+[!#\94!/Gl6SCn!sj&!#OO$SCo!sj,!/Gr45!/Gr6SCpQ9NQ!5|I%!#sF,M!$_5<QCkQClQCmQCnQCoQCpQ9RQ!5y;+5[!$FN$\!sx+L!,+F=!ss6!5ws6CqO9QCqO!5ws2p!6+m$P!u}&!5v|0O2!sT6Z!#8O+!5wR=:O!'\=-6?p+06!1vy~!1vyY6!%|~,!3:g$6Kp+06!1vv+!#4v%!sM,!1vv86=p+06<p!#vI'p+069p!#5#:!#4f0!1vv:6!1vv95!1vv5!#v{%!#4f-!}^$k!#4f2!1vv75!1vv55!1vv25!1vv~!1vvS0!zT0\!u>&]!zT,Q1l!5o;$p!#u'$!sF$!6#H$SCrQ!5w6+!sF%CrQ!5w#3>!{+1Cp+06!-'r~!-'rY6!+I8+5oO2SCsp+06O!yX%!{/+Jp+06!+hL+5nO2SCt!{27!#=A$p!}n+p!{F@!{206!-'u:6!-'u96!-'u5!#=s%!{2/R!s8$!{23!1nZ75!-'r2SCu!t7'!{50!1n]~!1n]U!zj+!,wz%5!6#^&!/o0%!5vA&p!6#y$!sI$!6#_$Q!5v7+p!6#t$!sC$b!sC&!5un2B!{<1Gp+06!1f~~!1f~Y6!%hG+63!#7B$S!y_%!{9+Np+06!+_B+62O2SC!%nW66Ep+06Dp!}{+p!{M@!{91!1f~:6!1f~96!1f~5!#FB%!{9/V!s8$!{926!1f~76!1f~56!1f~26!1f~~!1f~R!#AU$f0Q9l!zz$n!5l9'p!5~;$!z`$!5}t%!5tg+p!5~1$!#Gq&!sC$!5tC2F!z}1!#=F$!z}~!z}[!%`h+6!$FE$6W!yK%!z}+Rp+06!1_K+6!1_K86Ip+06Hp!}a+p!{6@!zz1!1_K:6!1_K96!1_K5!#@Q%!zz/Z!s8$!zz3!1_K76!1_K56!1_K266!zz~!zzY!{$,u!zz0g!z]&!5}&&v!zz/h!sC&!5|f%!5sP,!5sC,p+01j!#BV+f!vQ$!5sC,Q!5s7+p!5}Z$!sQ$j!sQ%=O4Q:NQ!5bE%p!6}c%5l!5bH&3RNSCw!5bH$Cxf?!5bH'!sQ-CxO4!s;-!t/&l!#kg+Cx!5bN%?O4fHf1!5bN2p!6S9%5k!$-Z%CwQ2!5bQ&>!,aK$!5bQ-5!&fo$SCy!yJ'!%;h&lp+05o!-;D:6QO!-::'!%;P$!#><0!-;DE!ui$nQCy!t0:P!t0-nO2SCz!t30n!-;D$CyO2SC{!sA+QC!:Sl$!-;D$C|!~Z$AQ1W!s?,XO3SC}O2SC~O2SD0O2fRQ8rQCzQD0p+05c!s4${QC~!#Q>%!/1i%D!5vZ+5l!#{h4n!#{h6D!,Pb%5!5t_%D3!sj,nO2SD4!#Rq160!#Rq6D5!sm&!-3i%D6!sm,!s6$7!#Rt2o!#Rt6D8!-=T,!#ZN$!v~$d!#Rt>{e!v-$|QC}QD1QD2QD3QD5QD6QD8!-=T,!sv$5cO!-=T<C|eQ4b!wP+!5]V05!&jK$SD9Q!-=a-D9!$dL+!s3,!$gC-!s;&!-=a75!92v%D!-1Y%D;O2Q1{QD;!w+0Q4oQ!sI&!-=a76!/uy%D!-0u$SD=O2Q1IQD=!-=a3!sI&!-=a46!5lL%D>!zF,!s]'yQ!s<'!-=a36!5`e%D!->&%D?!s],_Q!s<'!sW/!5`A%D!-=|+4b!so%!$j126!/=}+!$_&$63!$j1/!s5&SDA!$g%2!s@&!-=g46!58f$SDB!w/&B!zF0!-6H$!sK&!-=d46!5,Z%D!-=d%D!-=d6!sK&!4v@16!5`,%!-6H2!s>'!-=n06!5`$%DD!s3$!vq-!sC,!sS,8!s6+!vh%:!$bU%!$jk+6;Q!$jk06;!~l&!si&!s5'!ve2!s=%!-=k46<!#3y%!;Xm%DE!#3c/!ve&!sK%!-=k46=!sd&F!ve&F!ve7!sK%!-=k16!5`&%!ve4>!sT2!t7%!5_f$SDG!s3$!ve2!5`'%!sS+@!s6+!ve%B!~e1p+06CQ!$p&06C!~\,!s5/!ve2C!~`7p+06D!}f&!-=n%D!-=n6!sK&!-=n46E!sd&!-=n%DI!ve7E!~N4p!#Nv$U!ve7F!~E4p!#kl$!t7$J!s3$!ve2G!~A-p+06H!s6+!-=qJ6N!-=q,6?!5PY~!5PY~!5PYGCyO2SDK!#>v$@!-=|/6P!#B4$DK!#<l$5SDLeQDL!4KI/!5Bc+6Rp!67x$!s~$D:O2SDMp!#XT&nQ!5PA0!5Ov,p!4NB%5n!5O_$DN!-99,!#Y$$!s@'O!yc+!5Oy,5m!5Oy$D!#:`$O2SDQQ!5Oy1D9O2SD!8-v$!#>@$S!5Oy'DNQDOp!&\G%1mQCu!$iO$?O4p+05Y!,~V+vQDQQDSQ:6Q!t1%!tN+GO2SDT!tN&!$/?@DPQDT!$?^e!vQ$m!$?^+m!5O/'!5M1%!$],$o!sH,o!5M1+5!9bs$QD7!#Bu2o!#Bu5!sZ&!9Wo-!ua'!#Bl11!#37/!sd0!9]s$QD4!#BY160!#BY5Q;MQ!5JJ%!#v0$1p+05FO!5JJHCwO2SDUg03SiSDV!5JJ/6Qp+01lQDR!vA+mQ!5JM$DUO1SDW!#~1,7p,3SRCp!#RC+BnQ!{<%!#bu$p!7+{&Lp+01HQCtQ7gQCtQBop+01@!,Q[$fofkp!#boT!-sF'p!#EO%!|5'Cwf!$cQ$>!$qK$DXp!|v'!$bP$!,qZ%Ct!,qe%Ag03UH!{x&BoO2Q1RQ2H!$$e%2g03Uf!~5,!5J/$;VQ;WQ!5Hv&!#H}%SDY!x0$M!x03!#IA5Z!,gD/!sl$6!6+^%D!-A[+62!y\5!6+[7D\!sj&!6+[%D!00z+61!#u=-D!-0H1SD^Q!5F$IDUQ!yE$!5F$3!4|S-5o!5E{6D!/Ab&Q<nO!#T4$!5Ei,AO2O1SD`Q!5Ed6Q;p!s+$r!t75!5Dg1DaO1SDb!wQ&cQ!5Db&Q;xQDcO4Q<nQ;yQ!5D52{Q!5C?$<m!5C?&DdO;pB013Bf7!5C615n!5/&$De!tG/!-$F'!5#]'Db!#CJ-Q!td&O2QDc!#K71!s@%!5C6=60!5@F4Dg!u\&!6%y%Dh!y{0Q4oQ!sI&!5C6=61!t#6!-Hw%D!6&3%D!6&34!sI&!5C6:62!s|6!%1<$!#Km2k!so2!tm23!so6!/^_%D!6&W/!s<'!si54!5C6A!#J['!#L6,5!#L62!#JA$O2QDC!#D[35!#L%:!#JH$SDm!wg&m!#L%66!#L%4DD!w?&D!#DN67!#Kt78!#Kt98!#Kt7!5E9$!s0$!#DK19!#Kq1:!#Kq1<!{K1p!#In$!#Kq0=!{O+F!vK4=!{Q7p!#J-'SDn!vK&n!{43!sK,!{60D!-bG%D!-bG6!#JQ&!#KZ1@!zI6!s>-!#KZ1!5E9$!s0$!vK2A!z2-p!#KG$!yp0!#J#&!#KW,E!#KW2!#Ie$O2QDI!vK4!#J%&!#KM3!#Il$SD!61K%D!9{M0!vK&!#J9&!#KM,D!:tG%DJ!vK7G!#K@7H!#K@9H!#K@7!5E9$!s0$!vK2I!#K=1J!#K==!5C6'<:Q<=Q<@Q!5@[;6O!#74%p!#74-qO1SDr!tP,!sa;1!4}K1!sX'SDsQ!5@S;6N!tA&t!tA/uO1SDv!5@S;6N!590$Dw!s[/xO1SDyO3Q!5?qI!5?N+DvQDy!58gQDuQDx!$I1bDtQDw!#Hmd!#wz$N!#HK'6N!5?$ODs!5?$:6P!#8?4!5>oA6P!$t_$Dz!s\:SD{!5>r/DrQ!5>a;6O!xW&|!xW/}O1SD~!5>a%!5><KDrQD~!xSSqQD}!xSdpQD|!xSfO!v/%!xS+O!5><M!5>1,D{!4k%/<eQ<hf0Q<iQ!5,g06S!5,g16A!-1F/C!s+$D!s+$!5,R~!5,R~!5,R6!#He&DYQDZ!->//D[QD\QD]QD^!-=#%<kQ!4~]+63O1p!$$D&6p!#?E$!#pB+!+eI$65p!%^u&Zp!%&`&ep!&4Y&ip!%1D&l!4~]Z!&-#$I!#H'$!4~];5nQDWO!4~]7A!#tu$p+060!#;%$!#O1$DM!#rO'!4~W5D_!#KR$!#M7$!zz$@QD`Q<oQ<pQ<sQ1IQ<tQ<zQ2vQ!4xy$Da!sY$!s1&!4xy<<~Q1PQ=0QDa!4we$QDaO2!#KE%DdO;p!#p?&1!4x,'61!4x,,7!$au+Df!4x,$E0!uV-!v611}O2SE!6,W-E2!4x:$E3!s['!#Yk?E0QE!4wMcDfQE2!skdeQE1!#[Een!v8%!#Z{'n!4x:R6!w5%!#4k+0!4x:8!#U4%Q!#Ss'0!#wr36!6['6!}R0=8Q!4lg262!}R%3!4lg06X!zp%6f!}k$4!&&w%p!&B{&cp!}Y'k!4lgM!#3H%O3f0p!7}a&^f1Og!$0a&h!#bO/6!9ap&!%AR$!#[8~!#[8=g03WDSE4p+01m!-/}%1C!$1&,lg03XUSE5p!wm$CxQDXf0!-=W/6!s'$S!%H<+D>!v~%Qp!$Ag/!xD$7gp!$8hIp!u4+!#`2$!wr$!3KW,oQ==f1O!'+<%2wO2i3`2c!-nS$`!-=U'2A!uG2Q!uB%1!uB9Up+06T!uB-!,M_$!$3G31!uB+!$;1Kp+06;!uB%!tP$3!uB+20!uB4SE!3Hh$`SE!&U6-!$=-%!$7&~!$7&Y!&OJ+6?O2SE8p+06_p+06!2QP+!$4{$!2QP+6>O!$7,7!yO%p!{w/6!|-$Lp!$9}'p!$7U'!$7,0!2QM:6!2QM96!2QM5!x-&!$7,-b!s8$Q1!$7,0!2QM76!2QM56!2QM26!2QM~!2QMPSE9!%F:4!y~'!%SQ3D<!{w%!we+!8XP$Mp+01IQCsQ7gQCs!#4Y%Af|!-=~$flp!~POp+069!%EY+p!|<$!#4T$n!#4T%2AQE7QE7f!-=S,O!-=S,P!%Dj1Vp+06U!uG7@O2SE!tA$!uk%p!8Mn&!#7&$QCv!uJ$v!uJ&D!#7&/p!$FpTk!#7&&p+066!uM%21!-=H1O!%G39!#4y62!#4y+SE;!#4|-!uk&BnQ!uW/!uH%!u0V!{0$6p!#a$$!#4j&1!#4j3!t}$`f0!6Eb/!%Ho-E7QE9Q1CQE6!uE1!u3~!u3>2!u3,!$F}/2O2!yX7!#6y~!#6yW!'12+6BO2SE!|W$bp+06!9mX+6]p+06!2p`+6!9mX86!~[-p!#70D!#6y0!9mX:6!9mX96!9mX5!x:&!#6y-e!s8$!#6y2!9mX76!9mX56!9mX26A!&pf~!&pfX!~%'4!#?|8Xp+06W!%cV16!2~[,!#@F&!xM+4!#@-'!$L8Fp!|?+!x8%8p!#jv$!|5'3Q==f4O!=Ar%!ty%5!ty&1!ty1Yp+06X!ty3!'Zg,!|V+!ty'5!ty+!$N8Kp+06?f1p!#FU&7!ty,4Q==f5O!1s</!%QE$!~$,!#?m&!~$~!~$Y!&2@+6FO2SE!zm$fp!|Q$!~$+ap!#BM0EO2SE>!~'7!yM%p!w:+p!~?@!~'1!9g]:6!9g]96!9g]5!x:&!~'/i!s8$!~'3!9g]76!9g]56!9g]26!9g]~!9g]U!|&%7!|&&3!|&1\p+06[!|&3!'VD,!|L'!xJ+!4~3'!#Ft3p!|9@!#R8$<p!#t-$!|&'7Q==f8OK!&:1$f5!zK$!{},^p+06!9_c1lQ=E!u#3!'HE&SE?p!#9P5<O2SE!52o%!#I7Gp!uA+f!u{$@!-E166`!#]#%E?O2SE!~f$>p!5'u$!,rl56`O!&eO-!s5$EA!v%,;!4[],SEB!x4%!-S-,:!&:z%wf0Q7gg03Ykp+06!'#H$!%}w1!uw'!vVC!4ur'E!wk$!x|&!vV+!4ur'!vNMp!{g$!s[%?!vT8!4ur&ECO2SE!y8$=!,CS$!vT8_!vT1_O2QED!vT,:!5-q>9O5!-Yp,!yd@!yO0!yBZ!s[&!yC'!x27!-X:E!wi2!4pZ'EE!u:/!wi'!4pZ'!#QTL!u#$!s[&A!wi8!4pZ&EEO2SE!xB$?p!51$$!wi7!4p]0!s5$EF!wi,<!50X8E!&2F$!-X]2!#TP%Q8:f;!-X];EG!sX/`!s]$Q8:f<!:6;9<!#<\0!sW&!#<\~!#<\X!2=#+6!$]+$6lp+06k!#<Y+!w|$!'__+6K!#G[8!y=%p!~2+p!#?J'p!#<t5!#<V0O!#<V:o!#<V9N!#<V5!z=%!#<V-o!s8$!#<V2L!#<V7L!#<V5N!#<V2K!#G[~!#G[U!-Xd6!~'2!'O-&SE!}<$!zF&E!:0s%!#LOGp!$}d+!#c@%!}y8c!}y'HO2SE!~W$Ap!515$!}y7!,qP0!s5$EI!}y,>!5,^B!#OC%Q8:f>!-X89!v%2!4qx'E!uD$!#Dq2!4qx'!#OaLp+06J!#d1&!-W{66!4qx&EJO2SE!sW$Bp!51;$!v37!4q{0!s5$EK!v3,?!v3Dcp+06bQ8@f?O!%590@!sO1d!sT$!#4?~!#4?X7!2=^+6PO2p+07!}B$o!#4?+kp+06!'_y+6O!#4?8!y6%p!{[+p!#4S?!#4?0S!#4?973!#4?9R!#4?5!yS%!#4?,73!s8$!#4?2P!#4?1Dz!#450R!#452O!#45~!#45U!}+@!'O~&SE!|B$!z_&E!9WE%!#NNBp!}+1!s[&F!-Wc66f!|z'LO2SE!sW$Dp!514$!|z7f!|z1fO2QEM!|z,A!50dG!uc2!,tz&SE!u'$!|s'!zh'C!#3i'!#QBFp!ur+!s[&G!-WA66g!um'NO2SE!s\$Ep!51:$!um7!,w:0!s5$EO!um,B!50j@!#>L&8GfC!#3g1D!#3g0h!tj%!#3g~!#3gX!2=z+6!-Mh$74!~8%!#3g'op+06!'`%+6S!#3g8!#W:$p!xV+p!#3{?!#3g0W!#3g:7!#3g9V!#3g5!yV%!#3g-7!s8$!#3g2T!#A$7T!#A$5V!#3q2S!%1[~!%1[Z!}4;!'Pr&SE!s5$!wf%QE!-I{%!#[PQ!s[&I!-Vt66!4{>&EPO2SE!s\$Gp!51=$!}&7!4{/0!s5$EQ!}&,D!50m6!uR2!,x<&SE!tw$!}=&E=!tu&!#H37p!uW;!s[&J!-VH66j!uR'RO2SE!sa$Hp!519$!uR7!,zJ0!s5$ES!uR,E!50i8!#=[&8MfG!#3N1H!sO1!#KU$!#3N~!#3NY9!#3#+!$/r$78!}w%!#3N&73p+07!'`E+6W!#3N8jp!#aJ&!#62$p!#3b?!#3N0[!#3N:;!#3N9Z!#3N5!yS%!#3N-;!s8$!#3N2X!#3N7X!#3N5Z!#3N2W!#3N~!#3NZ!|t5!'Qq,!wX&!x+,H!#=S'!#R:Ap!},1!s[&L!-VD66m!'H046!,yn+SE!sK$Kp+02H!-VD76m!}51mO2QET!}5,H!512;6n!tI6K!tI-!u>$Lp+02I!-V&76!'He0!s5$EU!tI,I!5186!#<J&8TfK!~V2L!sO0!#Il%!~V~!~V[!2>S+6!6%3$7<!}#%!~V+7p+07!'`:+6[!~V9n!ww$p!#5:'p!~j@!~V1_!~V;?!~V:^!~V6!#Lw$!~V/?!s8$!~V3\!~V8\!~V6^!~V3[!~V~!~V]!{k+70!{k6!4}l+p!#HP%2K!-Ul471!-Ul82L!-Ul16O!t26!4~3+!v<%!|l472!|l0!s5$!sm5O!sm+!}-,M!51H6!#:&&=[fO!}-2P!sO1!#G3$!}-~!}-[!&Zt+6!&Zt$7@!{W%!}-+;p+07!&Zt+!#l7$!}-47!sb$1p!#3j'p!}B@!}-1!&Zt:7!&Zt96!&Zt5!#J>%!}-/C!s8$!}-3!&Zt76!&Zt56!&Zt26_!%Kg~!%Kg`!#YD/!-UY72O!-UY16!4~A56Q!|Q6!-UY02P!-UY16S!sn6R!sn0!}?56!}?16!}?8S!}?6Q!51;6!#8k&=]fS!}?2T!sO1!#D|$!}?~!}?[!%mt+6d!}?%D!{h%!}?+?p+07!-3F+!#fj$!}?56p+07!s0$!#3{$p!}S@!}?1g!}?;G!}?:f!}?6!#H/$!}?/G!s8$!}?3d!}?8d!}?6f!}?3c!}?~!}?b!-UF1S!-UF16V!{N6U!|;4!sf+T!-UF16W!sf6!4~6+!w<%!|y1!9Fv0!s5$!si5W!|y6U!51-6!#8^&=_fW!|y2X!sO1!#CG$!|y~!|y[!%of+6h!|y%H!{J%!|y+Cp+07!-+a+6!2Qc87!sR$9p!#3]'p!}5@!|y1!2Qc:7!2Qc96!2Qc5!#FR%!|y/K!s8$!|y3h!|y8h!|y6!2Q]26g!#;:~!#;:a!|3'V!-U316!/#,56Y!|3@!2P50!s5$!si5Z!|36X!51'<7>!s{1>!s{8[!s{6Y!51'4!#8M&=`f[!}-2\!}-1!#CG$!}-~!}-[!%q[,!;_q$7L!{W%!}-+Gp+07!,~Z+6k!}-9>!wi$p!#3j'p!}B@!}-1o!}-;O!}-:n!}-6!#FR$!}-/O!s8$!}-3l!}-8l!}-6n!}-3k!#OJ~!#OJ[!{E0@!{E1@!{E8]!{E6[!51$47Bp+07AQ=af^O!-TG~!-TG]!#]m1!4k<,!xm$7N!-TG16n!&zZ$7gf!,oX27Ap!}`+p!{8E!{%'OO!-T5$BnO1SEVp!#Q4$!-T5~!-T5R!<C#/!#FA%!#49~!#49Y!$jN+70O2SEWp+07Pp!~e$!#4<'Kp+07!,{u+6o!#4<8!zx%p!x>J!#4</73!#4<:S!#4<872!#4<4!#IO%!#4<-S!s8$!#4<170!#4<670!#4<4!t4$!#4</o!$%S~!$%SR!-T2~!-T2W!~w17!,Jt,7Qp+07P!~w&EW!~m;!#EG$p!y_J!~m0!~e%4Q!-T&~!-T&~!-T&w!wX2!4l%,7R!w]$!-T&171!#7Q<D!wgP!wb65Q!-Sp~!-SpK!<K3/!#La%!#7A~!#7AY!$_f+74O2SEXp+07!#5j%!#7A'!#<^$!sP,3O2SEY!#7D6Fp+07Ep!x6J!#7D07!#7D:W!#7D96!#7D5!#Or$!#7D-W!s8$!#7D24!#7D74!#7D56!#7D173!$g]~!$g]X!ya~!ya=!y^$e!~a9!,Lz,!yd'!-Sm$EY!~W;!yQY!~W-7Q!-S[~!-S[~!-S[f!wG2!$m&,7U!wL$!-S[%EX!wG;G!wLP!wG68Q!-SS~!-SSC!#TM$h!#TM0!#RR$!#6w~!#6wY!%-|+78!wm%Xp+07!<[/+!#E,$!,}=+77O2SEZ!#6t6Jp+07Ip!#9^'p!x7@!#6t0;!#6t:[!#6t9:!#6t5!u=&!#6t,[!s8$!#6t28!#6t78!#6t5:!#6t27!#6t~!#6t~!#6tb!~J-h!~J9!,O2,!#;4$V!-SZ176!#BN<!yMLp+07@!~T6:Q!-SH~!-SH~!-SHU!w@2!4m4,!}u'!-SH$EZ!w6;!}bY!w6-;Q!-S6~!-S6;!#6\$l!#6\0!#Tr$!#6\~!#6\Y!$kr+7<O2SE[p+07\p+07[!#6_+!|:%!sP,;!#Vp8Np+07Mp!#9C'p!x4@!#6\0?!#6\:_!#6\9>!#6\5!#L^$!#6\-_!s8$!#6\2<!#6\7<!#6\5>!#6\2;!#6\~!#6\~!#6\Y!~9-k!~99!,Q?,7Zp+07Y!-S:179!#6S<!y?Gp!$#[+!~C5=Q!-S$~!-S$~!-S$D!w/2!4mn,!#>t$Z!-S$17:!w/+!-Rn2!}MM!w4$!w/6>Q!-Rn~!-Rn3!#6D$p!#6D0!#M7$!#6D~!#6DY!4[u+7@O2SE\p+07`p+07_!#6D+!wz%!sP,?O2SE]!#6G6!#[R$p!#9-'p!#6[?!#6G0C!#6G:c!#6G9B!#6G5!#@R$!#6G-c!s8$!#6G2@!#6G7@!#6G5B!#6G2?!#6G~!#6G~!#6GP!~5-n!~59!,SZ,7]p+07\!-Rr%E[!~'&!-Rj2!y#Cp!~51!~'6@Q!-Rj~!-Rj~!-Rj3!vl2!4nS,7^!vq$!-Rj17=!#5{'!-RX2!||H!v{,!vv6AQ!-RX~!-RX'=>!#5l-!#Gv$!#5l~!#5lY!4\r+7D!wX%dp+07c!#5i+_p+07!-#o+7CO2SE^!#5i6!v}$!#Z>$p!#UI'p!#5}:!#5i0G!#5i:g!#5i9F!#5i5!#;_$!#5i-g!s8$!#5i2D!#5i7D!#5i5F!#5i2C!#5i~!#5i~!#5iG!}r-q!}r9!,U],!#<'&!-RX$E]!}h&!-RF2!#;pY!}h-CQ!-RF~!-RF~!v[2!4ny,7a!v`$!-RF%E\!v[&!-R>2!|SC!v`2!v[6DQ!5/_~!5/_%x!#D20!#QR$!#5D~!#5DY!4]p+7HO2SE_p+07hp+07g!#5G+cp+07!-$c+7G!#SP8!#M^$p!#8''p!#5X?!#5D0K!#5D:k!#5D9J!#5D5!#;,$!#5D-k!s8$!#5D2H!#5D7H!#5D5J!#5D2G!#5D~!#5D~!#5D>!}^-t!}^9!,Wa,!x|&!-RB17B!#@/'!-R02!#;GLp+07L!}h6FQ!-R0~!-R0m!vT2!4oG,!#?'&!-R0$E^!vJ&!-Qv2!#>pY!vJ-GQ!5/\}|!#5+0!#;5$!#5+~!#5+Y!%I%+7LO2SE!tw$lp+07!%I++!#A@$!%I++7KO2SEa!#5/6!#Ha$p!#7n'p!#5C?!#5/0!%I/:7!%I/97!%I/5!|$&!#5/-o!s8$!#5/2!%I/77!%I/57!%I/27K!#5/~!#5/~!#5/5!}P-w!}P9!,Yb,7fp+07e!-Qz17E!#4~'!-Qh2!#:|Gp!$@Q+!}Z5IQ!-Qh~!-Qh\!vC2!4oz,!|;&!-Qh17F!vC+!-QV2!#>FL!vH$!vC6JQ!5/Ytp+!<cZ%!#4r+!#7>$!#4r~!#4rX8!%I\+7!%I\$8!}o$!%I\+!#@k$!%I\+7OO2SEb!#4o6bp!#H-'p!#Qw'p!#5':!#4o0!%I_:8!%I_97!%I_5!xT&!#4o,83!s8$!#4o2P!#4o7P!#4o5!%Ii27O!#4o~!#4o~!#4o+!}I-z!}I9!%14,7ip+07h!-Q`%E_!}?&!-QX2!#:LBp!}I1!}?6LQ!-QX~!-QXK!v$2!4pV,7!#L8$!-QX17I!#4K'!-QF2!#=]G!v7,!v26MQ!5/Ylp!<_z$!#4C-!#N?$!#4C~!#4CY!%J8+7TO2SEcp+084!~l%!#4F'op+07n!sP,!%J;8!#<f%p!#7&'p!#4W?!#4C0!%J;:8!%J;97!%J;5!xQ&!#4C-7!s8$!#4C2!%J;77!%J;57!%J;27S!#4C~!#4C~!}8/}!}89L!}8-!#H&%!-QM$Ea!}-&!-Q;2!#GoY!}--OQ!-Q;~!-Q;:!uo2!4q$,7m!ut$!-Q;%E`!uo&!-Q32!#<`B!ut2!uo6PQ!5/YhI!#3o0!w~%!#3o~!#3oY!%JY+7XO2SEdp+088!~@%!#3o&83p+08!%J\+7WO2SEe!#3r6!#8p$p!#6Y'p!#4-?!#3r0!%J_:8!%J_97!%J_5!xQ&!#3r-;!s8$!#3r2!%J_77!%J_57!%J_27W!#3r~!#3rv!|x,p!-Q:,!|{2O!|{-!#9O$!-Q:17N!#=~'!-Q$2!#FqL!w'$!},6RQ!-Q$~!-Q$+!uk2!4qQ,!#Il&!-Q$$Eb!ua&!-Pn2!#IYR5!ua4SQ!5/V`M!#3`/!u,&!#3`~!#3`Y!%Kc+7!%Kc$8<!~'%!#3]'7p+08!%Kc+7[O2SE!/zL67np!#8Q'p!#NO'p!#3q:!#3]0!%Kf:8!%Kf97!%Kf5!xK&!#3]-?!s8$!#3]2!%Kf77!%Kf57!%Kf27[!#3]~!#3]m!|g1D!|g9!;od,8!s'$1!-Px17Q!#3T'!-Pf2!#E}Gp!$Dw+7!|q4UQ!-Pfw!uZ2!,,V,!#;h%!-Pf17R!uZ+!-PT2!#H^L!u_$!-PT/!uZ%VQ!5/SXQ!#3E0!#Jr$!#3E~!#3EY!%Mz+7`O2SEgp+08@!}n%!#3H';p+08!%M}+7!%M}8!z@&p!#6+'p!#3Y?!#3E0!%M}:8!%M}97!%M}5!xH&!#3E-C!s8$!#3E2!%M}77!%M}57!%M}27_!#3E~!#3Ed!|`1G!|`9!;ps,8!x#$4!-P[%Ec!|V&!-PS2!#E8Bp!|`1!-PS/!|V%X!-PSj!uB2!4rQ,86!uG$!-PS17U!~|+!-PA2!#GcG!uQ,!-PA/!uL%Y!-PAL!-8o-!#Ip%!~m~!~m[!%OP+7dO2SEhp+08D!}>%!~m+?p+08!%OS+7cO2SEi!~p76!yy,p!#7e'p!#3+:!~p1!%OV:8!%OV97!%OV5!xA&!~p/G!s8$!~p3!%OV77!%OV57!%OV27c!~p~!~p]!|K1J!|K9X!|K-!#QC%!-P>$Ee!|A&!-P+2!#Q0R!-P+-!|A%[!-P+Y!u12Y!u1-9!u6$!-P+%Ed!u1&!-O|2!#FMB!u62!-O|/!u1%\!-O|C!#>='!%QN0!#Ha%!~N~!~N[!%P}+7hO2SE!s;$H!|t%!~N+Cp+08!%Q$+7gO2SEk!~N7:!wU,p!#K@'p!~b;!~N1!%Q':8!%Q'97!%Q'5!xH&!~N/K!s8$!~N3!%Q'77!%Q'57!%Q'27g!~N~!~NW!|:-M!|:9[!|:-!#CQ$!-P-17Z!#;j'!-Ot2!#OuLp+07d!-Ot/!|D%^!-OtC!t}2!0s[,!#R&&!-Ot$Ef!ts&!-Ob2!#QoR!-Ob-!ts%_!-Ob5E!&XH$!}|,!#G=$!-Ob%]O5!~S3^!~S1A!sZ$!~S~!~S[!%4J,mO2SEmp+08Mp+08!01v+!~c&!sP,lO2SEn!~S7!#>M$p+08=!wy,p!~l;!~S08!01v:8!01v97!01v5!xl&!~S/!y^$!01v27!01v%E!:z527!01v$SEp!~Y,SEq!t='!~\0!01|~!01|Ri3a4Hc6!-O{$ai3b3ms!'4n$!1D5-!#C5'VQ1iQE!>8w%\!-O{<7!4|4%ErO2O!'XG$H!wD%1I!|:$!-O{/Erp+070O!-O{17^QEr!-O{<7!3{D%Es!t2'!%Tm/8BO!%Tm-8BO!5/@-3]p!-On1Esp+071!-On28A!sm1AO2QEs!sn,\!uJ$O7Q>!}b$B!uT$!to&!0oy$!t<,!-N3&7^!'Al07^!'Al37!@HO9!sA&!'vi-!#S{$t!'p617b!'vl;7!@H^-p!#T:%!'vv07!@Hd7>D!-MO&7c!5,bD!v&+!3=$0!w?&!-FF,^p!-FF+7!3l$$SEu!-Dk16QO!-Dk/8:O!-D[/8;!s62AO!-FF4Evp!8~k$!-FF/7!0hq$SEw!-FF1Ew!-FF76R!tY2!tI3<!s62BO!-FF:ExO!-FF87!3jw%Ey!-FF$Ez!-FF$E{!-FF98EO!-FF98EO2SE|!-FF'!s1&!s$%!,&m%EzQ!-0h'Ey!-FF$E}O2SE~O2!sG6!-FF'F0Q>WQEzQE~!sk4XO2SF1!,&A$Ez!-FFKE}QF!'LsbQEyQEy!,&C%Ey!-FF8F2QF!{y'!'v5%F!+DA+7bO2SF!'zm27d!}N6SF!+DA%7!@Br$SF!+DA+7dO2SF7!}T3f!'zd6F!-Vk%7!4i\$SF9!sm,cO2SF:!}]3e!}]6SF;!-FV,!#@>%!-7E$7gf4p!$Zg&!#V|$!-FVCE{eO3Q!vJ%F3QF5QF6QF8QF9QF;Q!4zeWE!/J0,!{h%!sK%!~k,!-793EuQEv!-79'EV!}y$!#:>+Ep+08D!#:>%!#D@1E!3K,$8B!~t$!-7617a!#F5'!,us2!#VnGp!$'p+!-7$+F<!-7$%7e!-7$:b!-7$,BnQ>iQBm!#8,+_O2QEt!z93b!#8a<!#8;$QF!+L02!zO&!sZ2!-8+-!x5&!-8+~!-8+5;Q1;Q!-7r/F=O2SF>!-7r&F?!s}AF>!-7rS!t0%@Q1{QF=!-7rYF=!-4G$F@!-7r/!s=&SFAO2SFB!wg6!4Rc%FC!~0,a!#>34!4R`7FD!~t,UO2SFEQF!-e927!4RV7FF!y5,mO2SFG!y8$P!y83!#3I5HQ4b!ud+!-86'F!'{6&!-86$!um+IO2QF!+K_0!sC%!-3`'FB!w>$A!-860!t/'4bp!#5j$!+#s17gQ!+#s07!2|s$O!+EZ%!s5&SFJ!'y62!s@$!-5-1FJ!#=s$FJ!sk'!-5'&7!3dB%!tV%!;-=&!'zY+7!4dj&!'zY&7!3-o&!tV&!s5%SFK!tV4l!-864FK!tV&K!sk'!tV+!;-f%!tV%!+<5%!+#V,7nQ!+#V07!'~i&!tV&!+6G%FL!tV4n!-864F!>nl%FL!sk'!tV+!+=?$!-83~!-83~!-83XF>!-83hF?!-83~!-83dF=!-83-F@!-83~!-83%FB!zm%8!+86&!s3$!+Bz$QFI!z{%!s6'!s3%!sP%!#<f+QFA!-83/!$X9$!{[$!{o$a!-83~!-83=!#o@%!#?a9!?2p$!#Ze%!-83%Eg!#?W%!-8'2!#?RLp+07j!-8'/B!sI$d!-8':aO5g03[Qp!#ju&cp!#tG%!#ep%p!#AR+p!#Y|'!#AIjf7p!#`l%1Mp+06!-U{$7WQFCQFDQFEQFFQFGQFHQ7CQ7E!#F7,gp+07!3zo>1!#MG&c!==3&7bO2e!t%0!?%@0p!#;;'QF!+f%27!?cg6!?%9%7IQ7K!ti%ip!$4r$!td-!#>{B1{!ti$!?#4$f1f}OZ!>aB,!#_E&0!#_E%DQEi!wc,!4Ae$p!#^a'!#F<+!8Fl+!4Aj-!#v,Lp+07l!$=w0fQ1vp!4CE%3!#Z/+Np!#oB'O!#]$%36Q=bQF<f7!z=&e!-;WF!#f$1!1,u,!#xs&!-3#$Ei!|5&!-;B2!#x`R!-;B-!tv%g!-;B5FMf0O3SFN!-;B/!t{2!1'F,!#K9%!-73%Eh!t{&!-;72!#n~B!u$2!-;7/!t{%h!-;7?!yR6HQEkp!#zD%8F!'fB'!~B&!yR,fO2SF!=p-&!-+_-!#q4L!u4$!$5D0j!yU&R!yU1Rp!#jc'!yU,SFP!-;VDFN!ub>GQFO!u]$p+08E!'vY'!#jV'!ub'eO2SFQ!ub&!-=p-!u]M!wk$!$:\0i!ub&Q!ub1Qp!#mB'!ub/R!-<93!'l&2!wy&!|=&FMO2SFSO4!#m4+dO2!sU7!v76FQFQp!zd2p!#n>+Eh!v&&!zjf!$]8$h!v&&P!v&1!|E$!#W%$!v&/TO4!u?:!#oM~!#oMT!$M&+83O2SFUp+08Sp+08!,5x+8!vZ$!&CC+82O2SF!=hi6!wT&p!#<d0p!w]+p!#ok0!#oM0!,5x:8!,5x98!,5x5!xA&!#oM-V!s8$Q1!#oM/8!,5x78!,5x2SFW!t7'!#oG-8!,5{~!,5{P!-<X2!z$'FSQFTp+07^!-<X3e!-<X0f!'t<08Jp!$%%$!#:p<!11r,!#7&/QFO!#8s%!-<P2!#6oYOOf<!#8s%j!-<Pb!#wR&FRf0O5g03\e!sA+I!sF$QF!0J[~!0J[Y8!%gs+85O2SFXp+08!}\$!0g:+8!w&$!$o,+84O2SF!&/t6!wv&p!}aJ!}W1!0g=:8!0g=98!0g=5!xi&!}W/!uH$!0g=285!}W8!0g:2SFZ!t7'!}W0!0g=~!0g=Nf1f!'Ow$!#:`5IQ!$2h/ufqfmp!$2h+!$2['!4K|-!$2[R!$[7'p!$2[%p+01SOSSF[!#:c-Sp!$25,SF!3|i%!>iP&!u/'1Q!s\$F\!|2~!|2P@!vh&!$Q]+87O2SF]p+08Wp+08!,A^+8Rp+08!&Im+86O2SF!%SH6!~m&p!|<J!|21!,Aa:8!,Aa98!,Aa5!xI&!|2/!{L%!|23!,Aa78!,Aa2SF_!t7'!|20!,Ad~!,AdHf!=|A&3!x7&!%5b,jO2SF`p!#:/'!+-R'!#oq'!sP'i!#P1'!#T|'p!$01Dp!|B1!$Kz0m!|8&U!x7$!={~&p+08!%47,kO2SFap!$;E%8J!+2m$p!yH+QF`!tf&!#;S'p!$1vI!tk,!3I]/7n!tf&V!={I%!}v'Wp!#RJ'O4SFb!}W~!}WP?!vT&!'q9+8;!#>v$[p!{z$!}T+Vp+08!&D$+8:O2SFc!}T7!$6B$p!w=+p!}h@!}T1!7uB:8!7uB98!7uB5!x&&!}T/^!s8$!}T3!7uB78!7uB58!7uB28!7uB~!7uBJ!#O,$!#Q[$!y~'Vp!#^9'O4Q@k!y{~!y{L!yy&[QFcp!#6$&Yp!>+`&Dp!<@H%!#Aj%!yx,9O2SF!1wB&s!#aP$f!si$!ysLp+08C!#St0=!}X&eOS!tg8!{X,!t^&F!1xm6!tQS!{K0!<Is:8!<Is98!<Is5!#4J%!{K/]!s8$!{K3!<Is78!<Is58!<Is28!<Is~!<IsFp+01W!{'$!zz~!zzHZQFdp!zu&8Xp!>6y&Cf~p+08!x&$!0{A+88O2SF!%$@&r!#k:$fbp!yGOp+08B!#Xi0<!zw&d!zw+!td1!zw,!t^&F!%%k6!tQS!zw0!tQ-!zz4\!s?%!s=%E!#4=%!4i@&!{/';!sK/!#4b&!u:$!#<T$!{5/\!s8$!{53!3Mr78!0}#5!t:'!{8&!t7+!0},~!0},>fy!{0~!{00!{#7YQFep!#O1&Wp!>K5&Bf}p!#\='QF!&'H&qfm!$P{$p!yBOp+08A!#jF0;!yG&c!zr+!tW6!zu'!tT3!zu0!tTR!zu0!tT-!zu4[!s?%!zu1c!zu2:!sK/!zu'cp!#DF'!zu/[!s8$!zu3!&L378!&L35!t:'!zu-!t7$!&L9~!&L96fu!zm~!zd;XQ!#P$-p!>Rn&Af|p!#P-+!#Oy'!5IX'p!#OyT!#tZ/:!y6&b!zd+!tW<:!tW7!#QRo!tW&!#QU4!s?%!zg1b!zg29!sK/!zg'bp!#Qh>!#Q2%!s_%!z4-!s\$!#Q8~!#Q8-fq!z+y!y{7WQF^p!#L?'p!+YL,p+08Qp+08PQFX!xJ&!#EL%f!vD$!xELp+08?!$$F09!xJ&a!y{+!tWQ!y{0!tWR!y{0!tW-!y{4Y!s?%!y{1a!y{28!sK/!y{'ap!#Rz'!y{/Y!s8$!#5d2!<r178!<r15!t:'!zV-!t7$!<r7~012:fe!zNp!zE7VQ!#gP-p!#D|$fzp!#gS+!#gF'!#Do%f!yD$!#gFQ!$1T/8!xi&`!zB+!tTP!#htm!tT&!z?4X!s?%!z?1`!z?27!sK/!z?'`p!#i2>!#hT%!s_%!yd-!s\$!#hZzfa!y\g!yS7UQF!|h$!#I`$p!#CP$f!ug$Op+08NQFU!w}&!#CP%f]p!wxOp+08=!$mv+p!#c<$!w}$_!yS+!tTR!yS+!tTR!yS0!tT-!yS4W!s?%!yS1_!yS26!sK/!yS'_p!#`^'!yS/W!s8$!#4l2!&xU78!&xU5!t:'!z--!t7$!&x[rf]!y~^!yu7TQ!$#M-p!+p[&p!$#P+!$#C'!5e;'p!xBOp+08<!$vb+p!$#C%p+01^!yu+!tTT!$$qi!tT&!yu4V!s?%!yu1^!yu25!sK/!yu'^p!$%/>!$$Q%!s_%!yB-!s\$!$$WjfY!y:U!y17SQF!u,$!#G&$p!+t=&p!#fv'!#XU+1O2SF!%M8&!+t#-!wcMp+08;!%9h+p!#yW$!wh$]!y>+!taE!tT45!tTV!y>0!tT-!y>4U!s?%!y>1]!y>24!sK/!y>']p!#xl'!y>/!{l$2!#452!=>U782!#455!t:&!yq-!t7$!=>XbfU!yiL!y`7RQFfp!#Fg'f~fzfvp!#e0'!y],0O2SFg!x/&!#A?%fZp!x&Op+08:!%4w+p!#7U$!x/$\!y]+!t^B!tQh!yZ0!tQ-!yZ4T!s?%!yZ1\!yZ23!sK/!yZ'\p!$#C'!yZ/!s|$!1z:28!1z:78!1z:5!t:'!yZ-!t7$!1z@ZfQ!yRC!yI7QQFgp!#Eq'f}fyfup!#cZ'!#xG+oO2SF!$>^&!5O~'p!wqOp+089!%0,/83!wv&[!yI+!t^B!tQj!yI-!tQ-!yI4S!s?%!yI1[!yI22!sK/!yI'[p!$7?'!yI/S!s8$!yI3!3w]%Fi!yL3!'K+$SFj!yO1!t@&!yO-[!wi$!yORfM!yG:!y>7PQFhp!#E\'!,1~$p!$;@,!y>'nO2SF!$1<&!,1h-!wfMp+088!%8:/82!wk&Z!y>+!t^B!tQl!y>+!tQ-!y>4R!s?%!y>1Z!y>21!sK/!y>'Zp!$Ge'!y>/R!x>%!y>17!-Yk77!5^_5!t:'!y8-Z!$&%$!y8IfI!y01!y#7OQFkp!#Df'!,5V$p!$>V+E!9=c&!,E7-!wBMp+087f!4L;-81!wG&Y!xr+!tQ~!tQ2!xr&!tQ-!xr4Q!s?%!xr1Y!xr20!sK/!xr'Yp!$MT'!xr/Q!$-{%!xr1!=`<$SFl!xu3!,Qi%Fm!xx1!t@&!xx-!t=$!=`HBfE!xp$!xg7NQ!%=-/zfvfrp!#_#'Q!%<y'!$XC'p!w7Op+086!%M5/80!w<&X!xg+!tQ~!tQ40!tQ2!xg4P!s?%!xg1X!xg1!xM$!sK+!xg'Xp+!%>b=!%=~%!s_%!x--!s\$!%>+:f!-NA$!wu-MQEnp!#BR'fyfufqp!#\]'QF!&M_&!$_7'p!vEOp+085!%T70o!vJ&WOSSFnQFn!vP4O!sE%3SFo!vS0WO2SFp!vV0n!sQ+qQ1lQFb!vE,O!u~%!|-2!'mS77!'mS+SFr!|'%SFs!t/-5SFt!w%,Wp+07!'mb$SFuO2SFvO2SFwO2SFxO2SFy!--d%iQFnO2Q8rQFoQFyp+01L!s4$pQFxp+01H!s4$qQFwg03^5SFz!uO-3j!t;$Q!s;05\!s@$!s;16a!s@'6Qp+05IO6p+03W!s,$1DO6!t5$bQFvf0!s1$tQFu!/cs$!vF-24QFr!6TR$F{!u|%Q!u|/!/bz$!sW'FsQ!%<S0!u&/!+G<$<!/bj$F{!5C2+Eo!/S|+!%F5$!/aI+Fl!/bP+!#4V$SF|f0QF!/f8'f0O1!/a|/Fi!/bO+!#A=$!/ah8!/ab>!u`%O8!6Ww+j!xS0p!:oJ%7=!wZ-!uq-!$cI$!-ZJ%7k!-ZJ+22O2O1SF}O2SF!-VI%7!@vZ%G!5#A+7k!%'Z4!@v`7G!/&a%!$~/%SG!%B+,m!-3z37!@vi7G!5#?%7!5c^%G!5#?+7l!%Bp4n!%'n6G!=Nf-7o!/_LH7kQ:9O2SG6!s6+!u;%!;O$'!s;&fO2SG8Q!s>$!,dp?G6QG8!,c>d!$uo$k!,bT'!wU$:9Q1fQ:FOBQG7QG7!%=k%G7O2O<QG0QG1QG2QG3QG4QG5Q:GQ!=JP%!v-?O!w3$F~!sn$!/]F/7!#=F3lQF!#4A%Q:JpB!6R;0!-Fw&!s$Ci3c4ST!Cbp$3cf4!$Zm+f!52\%1!{p%10!52\,!$ji+O8i3d3Hc!%Kw$di3e2!s2&eO8i3f3W7'pB213fi3g2W!A>T$g!s+$ai3h3FR4!s3$hi3i3AC!s3%ii3j5PRES!s5%ji3k3ST!s3%!5Pu$ap+01Nf0fl!-H/%|i3l2F!%Nz$l!u1'01!u1,!;ik$!sR'm2w!%P]$m!sREn2w!$^-$n!sREo2w!tR%o!sREp2w3!sR$p!sREq2d!vt%q!sREr2d!uR%r!sREs2d!uR%s!sREt2d!uR%t!sREu2d!uR%u!sREv2d2!sR$v!sREw2d!:+,$w!sREx2w!s~%x!sREy2w!s~%y!sREz2w!s2$3z!sRA3!<[d$!,sD$j!|]G3ki3{3WM!w,%{!t,+!sY:i3|3MI!sS%|!sSE}4ART!sT%}!u07!sT/!sFCi3~3RS!y}%~!uQ+1!uQ=2>!vwC!v?Hb!sl=i401epB2140i413Hc6!s3$!xE$41i422MR!s2$2!t~H!ywE432c!ux$43O4O6i442C!tB%4i453CS3!s3$5i465CALL!s5%6i472B!s2%7i483BJ!s3%8i493_H!t+$49!s+$!6}T$=i4:3LJ!|^$4:!xVC!sF]i4;3S!t5&;i4<3sj!s3%<!sZ7!v%'2140!tu'=3WF!sY%=!tU?2!v\$>3BN!up%>i4?4AC!B'N$4?i4@3Hc5!sn$@i4A2!s2&A!w+%B3W5'!sP$Bi4C2W5!s2$!,v7$^i4D3FR!so%Di4E3AC!s3%Ei4F5PRE!w[&Fi4G3ST!s3%!;{D$^!#9I44H2!uF&H!x|EI2v!x|%I!sREJ2v!uJ%J!sREK2v!}k$4K!sREL2v!t~%L!sREM3c!CzT$4M!sSEN3c!Czr$4N!sSEO3c!C{8$4O!sSEP3c!#?d$4P!sSEQ3c!C{t$4Q!sSER3c!C|:$4R!sSES3c!C|X$4S!sSET2v2!sR$T!sREU2v!#41$U!sREV2v!s2$4V!sRA3^i4W5SEAL!x\%W!s+$F!s['!#6@>4Gi4X3WM!s_%X!t6+!#9+:4Y3MI!sS%Y!sSEZ4ART!sT%Z!u97!sT/!sFCi4[3RS!{a%!5QA'!#7Y:i4\2m!tG%\!w-C!vEG3_!sl?!#9Z$]3Hc!tm%]i4^2!s2&^!#4T$_2!#FJ$4_i4`3CD2!s3$`i4a4ACC!s4%ai4b5CALL!s5%bi4c3Hc!u<%ci4d2!s2&d!sy%e3W3!#5O$ei4f2W!#4k$fi4g3XS!si%!#H#$Wi4h3FR!s9%hi4i3A!t@&ii4!#H#$!s5%ji4k3ST!s3%!#H#$W!#5\5l2!6lP$4!#H#D4m2u!#5\$!#H#D4n2u!#5\$!#H#D4o2u!v~%!#H#D4p2u!vW%!#H#D4q2b!u^$4!#H#D4r2b!uR%!#H#D4s2b!uR%!#H#D4t2b!uR%!#H#D4u2b!uR%!#H#D4v2b!w~%!#H#D4w2b!#4U$!#A-Ex2u!s~%!#H#D4y2u!s~%!#H#D4z2u!s2$4!#H#BWp!#H#'4!#H#G4ki4{3WM!u,%!#H#D4|3MI!sS%!#H#D4}4ART!sT%!#H#d4~3RS!ss%!#H#Ci502m!sR$50!v}C!vEG3X!sl?2140i513Hc!tA%1i522!s2&2O4O6i532!#3o$53i543CS1!s3$4i555CALL!s5%5i562B!s2%6i574TP!s@&7i583BJ!s3%8!uz$9!t,$!#G/&593LJ!yf$59!w^C!sF]i5:3S!t5&:i5;3sj!s3%;!sZ7!v=/!tu'<3WF!sY%<!tU?2!x2$=3AC!ui%=i5>4ART!s4%>i5?4H!#?}%5?i5@3ST!s|%@i5A3FR!s3%A!xICi5B3MI!sS%B!z?D5C3WM!sS%C!sSED3MU!sS%D!{aD?!#\K5!t#<E3jk!t#%E!{ACi5F2m!sR%F!{mh9!{mEG3Hc!tA%Gi5H2!s2&H!{m%I3W1'!x2$Ii5J2W!x>%Ji5K3TPL!s3$Ki5L4NUL!tE$5Li5M3XS!s3%M!w<EN4PRE!sT%N!sT?212X!t='O4ACCK!s4$Oi5P3SH!sA%Pi5Q3AGT!s3$Qi5R2K!s2%Ri5S4EU3!~0%Si5T3TLO!s3$Ti5U3FSP!s3$!/hB$}p!}e+3=!}2Ci5V2FR!u6$V!udEW2FP!sR$W!ubB|i5X2FS!sR$Xi5Y2FA!s2$Y!};EZ2H!sR%Zi5[3RNG!s3$[i5\4ACC!w1%\!s+$Ki5]2T8!s2$]i5^3F!#8J$5^i5_3F!}X&_i5`3INF!s3$`i5a3U1!{b$5ai5b2UT!s2$bi5c3LOU!s3$ci5d3SHL!s3$di5e3LO!uB%ei5f3LOW!s3$fi5g4STK!tb%gi5h3MI!s3%hi5i4ART!s4%ii5j3MS!t8%ji5k3FDO!s3$!#Cq$`i5l2k!sE%li5m2f!s2%mi5n1!s1%ni5o3usp!s3$oi5p2lo!s2$!s8$3<i5q2fc!s8$qi5r1!ue%!?-0$I!s+$!#hg$K!s+$Li5s3s1!v?%si5t3s1!ty%ti5u2s!#8:$ui5v2s!v~%vi5w2s7!s2$wi5x2!&7k$5xi5y2s5!s2$yi5z2!1a$$5zi5{2s3!s2${i5|2!8@]$5!~5%M!s+$N!s+$!v#$3!ym$3Q!s+$!zM$3Si5}2!>2A$5}i5~2s!tp%!5z@$!v4$3!wu$3Vi602t!v#$60i612g!s2%1i622ra!s2$2i632P!tF$63i642Σ!s2$4o").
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
  MSsvc (mkR (wz 0xb5c60) (wz (usp + -96)) gp tp (wz T) t1 t2 (wz 577) (wz D_iface.SSP_GUARD)
             (wz (-100)) (wz T) (wz 33345) (wz 384) (wz 0) (wz 0) (wz 0) (wz 56)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0xbfe24) (wz 56) fc None m5 (seg_rom asegs).

(** From open(t, 577, 384)'s entry to its openat trap (MuslSealA's openC_walkA), in every configuration: the trap's
    node is the write-create open of the sealed name, safe, and the frame, the client's bytes and the name kept. *)
Lemma mk_walk : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model)
    (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m4 : mem) (lo usp T : Z) (g : word) (c : config),
  mat_stable PMc -> ART RT Σ m4 -> mem_inv asegs m4 -> stk asegs m4 lo usp -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  SEGTOP_A <= lo -> shad USTACK_TOP <= lo -> lo + 128 <= usp -> usp + 16 <= USTACK_TOP -> 0 <= T -> T + 12 <= lo ->
  ro_cells asegs m4 D_iface.SSP_GUARD [C8 g] -> bytes_at asegs m4 T (gz_bytes (GZIO_NAME ++ [0])) ->
  ASTA RT Σ (pin PMc mo0) (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz T) (wz 577) (wz 384) a3 a4 a5 a6 a7 s2 s3 s4
                                 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc D_iface.e_open m4)) c ->
  cps asegs (eq c) (fun c1 => exists (m5 : mem) (junk : list byte),
      ASTA RT Σ (pin PMc mo0)
        (eq (mk_svc ra gp tp t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc usp T m5)) c1
      /\ at_node asegs (NOpenF (bytes_of GZIO_NAME) OPEN_FL)
           (mk_svc ra gp tp t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc usp T m5)
      /\ nsafe (NOpenF (bytes_of GZIO_NAME) OPEN_FL) mo0
      /\ ACP Σ usp (fun _ => False) m4 m5 /\ wmono asegs m4 m5 /\ mem_inv asegs m5 /\ ART RT Σ m5
      /\ rw_cells asegs m5 (usp + -96) [CB 16 junk; C8 g; C8 s1; C8 s0; C8 ra; C8 (wz 384); C8 a3; C8 a4; C8 a5;
                                         C8 a6; C8 a7]
      /\ stk asegs m5 lo (usp + -96) /\ bytes_at asegs m5 T (gz_bytes (GZIO_NAME ++ [0]))).
Proof.
  intros until c. intros MST ART4 MI4 STK4 LOW LOS SHL LOU UT T0 TLO SSP4 BN4 HA.
  pose proof (af_got_lib RT AF Σ m4 ART4) as (_ & GOT).
  pose proof (openC_walkA usp T ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m4
                lo g STK4 LOS ltac:(ul) ltac:(ul) GOT SSP4 MI4) as W1.
  lazymatch type of W1 with evt asegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W1) end.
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
  assert (BN5 : bytes_at asegs m5 T (gz_bytes (GZIO_NAME ++ [0]))).
  { apply (bytes_at_agree asegs m4 m5 _ _ BN4). intros x Hx.
    change (Z.of_nat (length (gz_bytes (GZIO_NAME ++ [0])))) with 12 in Hx.
    apply MU5. cbn [outside]. split; [| exact I]. ul. }
  exists m5, junk. split; [exact Hc1'|]. split.
  { unfold at_node, mk_svc. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact NAME11_nz|]. split; [reflexivity|].
    change (areg (MSsvc (mkR (wz 0xb5c60) (wz (usp + -96)) gp tp (wz T) t1 t2 (wz 577) (wz D_iface.SSP_GUARD)
                            (wz (-100)) (wz T) (wz 33345) (wz 384) (wz 0) (wz 0) (wz 0) (wz 56)
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz 0xbfe24) (wz 56) fc None m5 (seg_rom asegs)) 11) with (wz T).
    rewrite unsigned_lit by ul.
    split; [exact BN5 | change (Z.of_nat (length (bytes_of GZIO_NAME))) with 11; ul]. }
  split.
  { cbn [nsafe]. unfold OPEN_FL. split; [lia|]. split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|].
    split; [vm_compute; lia|]. split; vm_compute; reflexivity. }
  split; [exact AC5|]. split; [exact WM5|]. split; [exact MI5|]. split; [exact ART5|]. split; [exact FR5|].
  split; [exact ST5 | exact BN5].
Qed.

(** The forced-only trap (GzAH/MuslBridgeA's [trap_openF]): a hypothesis here, so that this file builds in both
    configurations (GzAInstP/HarnessMkFO gives it; the equivalence row's walk is projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzAInstP/HarnessMkW's). *)
Hypothesis TRAPF : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model) (msT : machine_state) (ct : config)
    (p : list byte) (fl : Z),
  ASTA RT Σ (pin PMc mo0) (eq msT) ct ->
  at_node asegs (NOpenF p fl) msT -> nsafe (NOpenF p fl) mo0 ->
  cps asegs (eq ct) (fun c' => exists (eff : SyscallEffect) (mo1 : Model),
      gnstepA (NOpenF p fl) mo0 (strip eff) mo1 [] /\ obsF mo1 (cfg_model c')
      /\ ASTA RT Σ (fun _ => True) (eq (nretA msT eff)) c').

(** From open(t, 577, 384)'s entry through its openat trap: every answer lps keeps is a gnstepA step of the
    write-create node from the pinned model [mo0], and the run goes on after the trap. *)
Lemma mk_trap : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model)
    (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m4 : mem) (lo usp T : Z) (g : word) (c : config),
  mat_stable PMc -> ART RT Σ m4 -> mem_inv asegs m4 -> stk asegs m4 lo usp -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  SEGTOP_A <= lo -> shad USTACK_TOP <= lo -> lo + 128 <= usp -> usp + 16 <= USTACK_TOP -> 0 <= T -> T + 12 <= lo ->
  ro_cells asegs m4 D_iface.SSP_GUARD [C8 g] -> bytes_at asegs m4 T (gz_bytes (GZIO_NAME ++ [0])) ->
  ASTA RT Σ (pin PMc mo0) (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz T) (wz 577) (wz 384) a3 a4 a5 a6 a7 s2 s3 s4
                                 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc D_iface.e_open m4)) c ->
  cps asegs (eq c) (fun c' => exists (m5 : mem) (junk : list byte) (eff : SyscallEffect) (mo1 : Model),
      gnstepA (NOpenF (bytes_of GZIO_NAME) OPEN_FL) mo0 (strip eff) mo1 [] /\ obsF mo1 (cfg_model c')
      /\ ASTA RT Σ (fun _ => True)
           (eq (nretA (MSsvc (mkR (wz 0xb5c60) (wz (usp + -96)) gp tp (wz T) t1 t2 (wz 577) (wz D_iface.SSP_GUARD)
                                 (wz (-100)) (wz T) (wz 33345) (wz 384) (wz 0) (wz 0) (wz 0) (wz 56)
                                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                             F (wz 0xbfe24) (wz 56) fc None m5 (seg_rom asegs)) eff)) c'
      /\ ACP Σ usp (fun _ => False) m4 m5 /\ wmono asegs m4 m5 /\ mem_inv asegs m5 /\ ART RT Σ m5
      /\ rw_cells asegs m5 (usp + -96) [CB 16 junk; C8 g; C8 s1; C8 s0; C8 ra; C8 (wz 384); C8 a3; C8 a4; C8 a5;
                                         C8 a6; C8 a7]
      /\ stk asegs m5 lo (usp + -96) /\ bytes_at asegs m5 T (gz_bytes (GZIO_NAME ++ [0]))).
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

(** A model [ret] over an evt stretch from a pinned config (WalkA's [implMA_ret_evt] at the instance). *)
Lemma retA : forall {A} (a : A) (s : GSt) (Q : A -> GSt -> config -> Prop) (Σ : rts RT) PMc mo0
    (Pm Pm' : machine_state -> Prop) c,
  mat_stable PMc -> ASTA RT Σ (pin PMc mo0) Pm c -> (forall ms, Pm ms -> evt asegs Pm' ms) ->
  (forall c', ASTA RT Σ (pin PMc mo0) Pm' c' -> Q a s c') -> implMA asegs node gnstepA obsF (mret a) s Q c.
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
  assert (MK : cps asegs (eq cf) (fun c' => exists (m5 : mem) (junk : list byte)
        (t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (eff : SyscallEffect) (mo1 : Model),
      gnstepA (NOpenF (bytes_of GZIO_NAME) OPEN_FL) mo0 (strip eff) mo1 [] /\ obsF mo1 (cfg_model c')
      /\ ASTA RT Σ (fun _ => True)
           (eq (nretA (MSsvc (mkR (wz 0xb5c60) (wz (usp + -96)) gp tp (wz T) t1' t2' (wz 577) (wz D_iface.SSP_GUARD)
                                 (wz (-100)) (wz T) (wz 33345) (wz 384) (wz 0) (wz 0) (wz 0) (wz 56)
                                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                             F' (wz 0xbfe24) (wz 56) fc None m5 (seg_rom asegs)) eff)) c'
      /\ ACP Σ usp (fun x => T + 5 <= x < T + 11) m m5 /\ wmono asegs m m5 /\ mem_inv asegs m5 /\ ART RT Σ m5
      /\ rw_cells asegs m5 (usp + -96) [CB 16 junk; C8 g; C8 s1; C8 s0; C8 ra; C8 (wz 384); C8 a3'; C8 a4'; C8 a5';
                                         C8 a6'; C8 a7']
      /\ stk asegs m5 lo (usp + -96) /\ bytes_at asegs m5 T (gz_bytes (GZIO_NAME ++ [0])))).
  { eapply cps_seq.
    { exact (mk_seal Σ (pin PMc mo0) ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
               t5 t6 F fc m lo usp T fT kT cf (pin_fdfs_only PMc mo0 FDO) (pin_mat_stable PMc mo0 MST) ART0 MI STK0 LOW
               LOI SH ltac:(ul) UTOP U16 INFS FT1 FT2 T8 TPL ACC0 RNG HAp). }
    apply cps_of_each. intros c4 Hc4.
    destruct (ASTA_unpack RT Σ _ _ c4 Hc4) as (ms4 & (m4 & t0' & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5'
                                                & t6' & F' & -> & ART4 & MI4 & WM4 & ST4 & AC4 & BN4) & Hc4').
    clear Hc4.
    assert (SSP4 : ro_cells asegs m4 D_iface.SSP_GUARD [C8 g]).
    { apply (ro_cells_agree asegs m m4 _ _ SSP). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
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
      wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo usp -> ART RT Σ m' ->
      a0' = gzw (match rr with inl fd => fd | inr _ => -1 end) ->
      (match rr with inl fd => 3 <= fd <= 4096 | inr _ => True end) ->
      bytes_at asegs m' T (gz_bytes (GZIO_NAME ++ [0])) -> (exists v, rw_cells asegs m' D_defs.ERRNO_A [C4 v]) ->
      ASTA RT Σ (fun _ => True)
        (eq (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3'
                     t4' t5' t6') F' (ret_pc ra) fc None m' (seg_rom asegs))) c3 ->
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
  assert (SSP5 : ro_cells asegs m5 D_iface.SSP_GUARD [C8 g]).
  { apply (ro_cells_agree asegs m m5 _ _ SSP). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply AC5; [apply CSS; lia | cbv beta; lia]. }
  assert (ENO5 : rw_cells asegs m5 D_defs.ERRNO_A [C4 ve]).
  { apply (rw_cells_agree_nw asegs m m5 _ _ ENO). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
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
    + apply (bytes_at_agree asegs m5 m6 _ _ BN5). intros x Hx.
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
