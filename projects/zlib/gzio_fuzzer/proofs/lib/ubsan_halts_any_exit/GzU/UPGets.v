(* SPDX-License-Identifier: MIT *)
(** * GzU.UPGets — on the UBSan image ([usegs]), from projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzRU/PGets.v — gzgets (zlib 1.3.1 gzread.c), its contract

    [gzgets_ok] is [GzReadContracts.gzgets_stmt] at [usegs] / [gzio_pc_u], over GzU/URGets' segments, musl's
    memchr ([GzU.UMemchrZ.memchr_z_u]) and memcpy ([GzU.UF_memcpy.memcpy_spec_u]), and the contracts
    of gz_fetch and gz_skip (section hypotheses: [FETCHC]; [SKIPC] = [GzU.UReadStmts.gz_skip_stmt_u]
    with its own stack budget [skip_stack]).  The model looks for the newline with [=? 10] on out's Z values while
    the machine compares bytes; they agree because out holds bytes (er_api's last conjunct: [pg_find_bytes]).  On UBSan gz_skip is a call where the plain build inlines its loop (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzRU/PGets's pg_skip and its
    model lemmas are gone), the test len = 1 is made on each arm, and the state's alignment comes from
    [UTrap.handle_align]; the rest follows projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzRU/PGets.v.

    The paths: NULL handle, len < 1, a write handle or a fatal error (NULL, [pg_ret_entry]); the pending seek
    (gz_skip, then its -1 or len = 1: NULL); len = 1 (NULL); the copy loop ([pg_main]: memchr for the newline in
    min(x.have, left) bytes of out and memcpy of the bytes through it ([pg_chr_cpy]), then the exit or the next round
    ([pg_cpy_exit], [pg_cpy_more]); or gz_fetch, and past = 1 at the end of the file); the exit ([pg_exit_bytes]:
    NULL when nothing was copied, else the NUL after the bytes and buf). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad StrFun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContracts GzRFrame RLook RFetch PAvail PFetch PRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap UGiPcs URLook UReadKit UPAvailKit URFetch
  UPReadKit UReadStmts UF_memcpy UMemchrZ URGets.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require ITree.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzC2W Require C2WErr14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_UPGets () := KReplay.lz_vm "#%>TI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes3nat00C!sE;7nat_indI99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit2Gz6GzDefs4gzst!t\>4list00C:!t<^3GzU6UPGets4Gets5pg_kc!syp7pg_mall!u>=prod00C!vTeRead<gz_load_loop!sz`4Spec5Monad1M!xc<3fst!vNp;!vN&_unrK!zH@1!tFp<!tF'bind!{i=sum!wre5GzOps5gbind!sri9gsys_readC!}4k_fdC56Stdlib6ZArith6BinInt1Z3min!sC=sub!tTkzlen!srj9GZ_MAXPUT!w9i4gret!~4=bool!y@k:sys_failedK!zX@2!w[=opp!sbA1K!#4P@1!wNj7set_eofK!#9{>2!sD=8positive03!si@1!v&=ltb!#5#<app!sC,5Lists7ListDef6first!{`=6to_nat!t&<4and!|%k7blocked!t;=negb!uz=eq!tXk9set_again!{Ti8gz_error!vHkZ_ERRNO!{F<6option!{He!#72'tr!u7$!z^@3!#3B15Logic4True!#@dq!#:y'true!#=Cx!#5a4!uE%3and!#CJ3!sA%2eq!#A+gDefs5x_pos!ssj3g_x!sqj6g_ski!#6w2!xX/1K!vU<!#77=list02I4!~;&9micromega:ZM!s1';!~P%!u3$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK2!#DA@2!u]N!v}C!tb76VarMap1t03!sD@2!sD@1I!sD?!wq75Tauto8GFormula08I!vNC7!sQ'0C!su;5eK!#Fi>4uni!t\?4ki!zc%!t|D4K!t|L1!y@>5PExpr!z]F3Op2!xM/!#?$<!ye=!ut%1!#9&C2!v}<8B!uK&C!zR@CZ!sT$Checker_soundK!#6-:!zr>bool01!t:A=!t:0C!zD<4f!y/0!v^=!#:Fp9pg_err_kc!#<wh6c!#M$$!#39;or!#A:j5!u0$!#LdjZ_OK!srj;Z_BUF_ERROR!ubnof!ssks_!#Dge!#<],trm!#Konin!#R&klput!u_kb_data!thkg_!wIl8in_avail!xAnize!xAosrcK!tkkz_src!#Rypa!#YQ>add!#I7sloadl!#6se!#b`%8gz!xp%I!#<&B!#Xli7gmalloc!z0mwant!#^:=ul!u/i6gfresh!ssi8gi_init2!#7?ket_z!|7j4gz_z03!#3jj!}|$!~trout!ucj5gzbuf!~sl6!#9}$!y<i5gfre!vVk;Z_MEM!#?BoAmsg_out_of_memory!yJkg_direc!#<pkg_junk!#H^A2I!|No!#X|j3s_z!yei4gun!#Ftj:set!wjq8set!wl$!#3-nhow!suj4GZIP!#8Klrese!vXk7g!#fO%!#;K;gtb!#SgF!#5[j4lg!uSl4COPY!yyohave!svoout!#QNmo!#K<k9set_xnex!#~0tavai!#EZm7gz_look!suj>gz_decomp!$&5d!vm,Bmsg_unexpected!#S[f!#x}%gi_inflat!zUk6s_a!y^m!{K$!svn:in_advanc!#D@kout_!#T]l>Z_STREA!#Abp;Z_NEED_DICT!syjCmsg!yQ'_corrup!uzk<Z_DATA!uxp4LO!#^gk>msg_data!#yro<!xh,ND!}Cmnou!#7&p:pg_dec!#7%m9!#62'!swj=gz_fetch!#7&n5g!#CWm8set!wa%!sviAmsg_st!}Bu6x!#@B$!yXslook!$A6r9!zX%!#>ZradI45stdpp9bitvector;definitions2bv00!$'F=N02C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!#Go;2ltC;!vMn5Paths6pg_inv!yEkg_seekC!$$87no!zTk5b_ptr!{Imnex!#`T=pow!$Iqsn'!xV>!|}q4pg_w!$/~8or!#V$a3Lib3Arr5u8a!#u'a!u,%Image5useg!$0rc5GzRel8gz_bytes!$<9<of!$<9?6length!$=@:5skip!#_Zc;GzContracts7gz_used!~Lv7pg_from!xcd2FP4frm0!vt34Znat5Nat2Z9is_nonneg!wA<8min_spec!$#G59SatDivModCZ_mod!sr&!sy'!#79?;bv_unsigne!$Jx<6modulo!sF<>pow_po!u;D:pow!sJ&!#o-;:comparison00!sp<7!sL%e!$-XD1!$-XH3!zUo5owned!w?A7Z_to_bv!~hfRGets9ugt_frame!u@o3gzf!tpcR?!#>b$!v=,gz_e!#:2kg_mod!#QZkGZ_READ!ujurd_!#Y1a!$[B,5implM!$_Ltl!syp6pg_upd!#8?rpost!szsstep!szo6api_ok!$5<<s!$\Sa3Lib3Mem8bytes_at!zpt6rd_!#@8cLib6MState2MS!sqd5Frame3mkR!#64j;UPC_GGT_C!#i4a6Common8PropExec7seg_rom!#KNystk!vlk!sqg3Mem7mem_inv!#Bjyhead!$Qi9x!#Hie4Step8rw_cell!#Gwi7gz!u,$!#::i6g_path!stj7g_leve!$8aj:g_strategy!v[i8msg_addr!wRjpad0_14!|Dj5munch!sskwmono!u^c!#:q/POS_MAX!#V\78eq_ind_!vxkgzf_r!y_e!#Gg/gz_o!$#Hj=GZ_STATE_SIZE!tuo6in_in!#~^mstar!$/smpas!tkn!$%Bg!~;&out_liveI!#V%96Foral!$qbb!#GX,9implM_ev!#A_c!#>y'ugt!s:$!#B[e!sz'<!#?u&EXIT!s{k7ugl_out!#RgH5!#SYD3!sIE4K!~lrfn0Q!tEE7!$^7E6!sJF5!sJF!u|F6I!#iD9?!s<2>Riscv!sE+=machine!#nf$!#@lb!#B1+>pg_zlen_!$v1%!s}j;!s}'app!#D+u=pg!|v%!#b{$!t/u;pg_arr!#C2d!t,-?pg_len_!#e&'!#<x03Nat3sub!#`\5;ZifyClasses;rew_iff_rev!$Lj=ax!snB5mkrel!#>L8!t,%fl!siEapp!sKB6!sK$!%%#+5!tx$8PeanoNa!ul,!#d9<;inj_sub_!uK98ZifyInst@!#hY$_!$}s$_eq!#dh=ax!#dh0!#9a$4List<!#i$$_!#hh$!uSA3inj!ta?7Inj_Z_Z!#Y:o8pg_used0!x'85proj1!sA=2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Lemma pg_byte_unsigned : forall v, 0 <= v < 256 -> bv_unsigned (Z_to_bv 8 v) = v.
Proof.
  intros v Hv. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. apply Z.mod_small. exact Hv.
Qed.

(** memchr's search and the model's [find] agree on a window of bytes. *)
Lemma pg_find_bytes : forall (w : list Z) (s : nat), Forall (fun v => 0 <= v < 256) w ->
  find (fun p => snd p =? 10) (combine (seq s (length w)) w)
  = match find_byte 10 (gz_bytes w) with Some i => Some ((s + i)%nat, nth i w 0) | None => None end.
Proof.
  induction w as [|v w IH]; intros s Hw; [reflexivity|].
  inversion Hw as [|? ? Hv Hw']; subst. cbn [length seq combine find gz_bytes map find_byte snd].
  rewrite pg_byte_unsigned by lia.
  destruct (Z.eqb_spec v 10) as [E|E].
  - subst v. rewrite Nat.add_0_r. reflexivity.
  - unfold gz_bytes in IH. rewrite (IH (S s) Hw').
    destruct (find_byte 10 (map (Z_to_bv 8) w)) as [i|]; [|reflexivity].
    cbn [nth]. rewrite Nat.add_succ_r. reflexivity.
Qed.

Lemma pg_gz_bytes_app : forall l1 l2, gz_bytes (l1 ++ l2) = gz_bytes l1 ++ gz_bytes l2.
Proof. intros l1 l2. unfold gz_bytes. apply map_app. Qed.

Lemma pg_len_gz_bytes : forall l, Z.of_nat (length (gz_bytes l)) = zlen l.
Proof. intros l. unfold gz_bytes, zlen. rewrite length_map. reflexivity. Qed.

Lemma pg_upd_app : forall {X} (l1 l2 : list X) x, upd (l1 ++ l2) (length l1) x = l1 ++ upd l2 0 x.
Proof. induction l1 as [|y l1 IH]; intros l2 x; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

(** The NUL after the bytes read: the string, and the caller's whole array. *)
Lemma pg_nul_bytes : forall (m : mem) Bf (acc : list Z) (rest : list byte),
  (1 <= length rest)%nat -> u8arr usegs m Bf (upd (gz_bytes acc ++ rest) (Z.to_nat (zlen acc)) (Z_to_bv 8 0)) ->
  bytes_at usegs m Bf (gz_bytes (acc ++ [0])) /\ rd_arr usegs m Bf (zlen acc + Z.of_nat (length rest)).
Proof.
  intros m Bf acc rest Hr U.
  assert (E : Z.to_nat (zlen acc) = length (gz_bytes acc)) by (unfold zlen, gz_bytes; rewrite length_map; lia).
  rewrite E, pg_upd_app in U.
  destruct rest as [|r0 rest']; [cbn in Hr; lia|]. cbn [upd] in U.
  split.
  - rewrite pg_gz_bytes_app. destruct U as [Ub _]. apply bytes_at_app in Ub. destruct Ub as [Ub1 Ub2].
    apply bytes_at_app. split; [exact Ub1|].
    change (Z_to_bv 8 0 :: rest') with ([Z_to_bv 8 0] ++ rest') in Ub2. apply bytes_at_app in Ub2. exact (proj1 Ub2).
  - exists (gz_bytes acc ++ Z_to_bv 8 0 :: rest'). split; [|exact U].
    rewrite length_app, Nat2Z.inj_add, pg_len_gz_bytes. cbn [length]. lia.
Qed.

Lemma pg_forall_lsub : forall (P : Z -> Prop) l off n, Forall P l -> Forall P (lsub l off n).
Proof.
  intros P l off n H. unfold lsub.
  rewrite <- (firstn_skipn (Z.to_nat off) l) in H. apply Forall_app in H. destruct H as [_ H].
  rewrite <- (firstn_skipn (Z.to_nat n) (skipn (Z.to_nat off) l)) in H. apply Forall_app in H. exact (proj1 H).
Qed.

(** An array where the memory is the same is still an array. *)
Lemma pg_u8arr_agree : forall (m m' : mem) a bs, u8arr usegs m a bs ->
  (forall x : word, a <= bv_unsigned x < a + Z.of_nat (length bs) -> m' x = m x) -> u8arr usegs m' a bs.
Proof.
  intros m m' a bs [[H0 [H1 H2]] [_ [_ H3]]] E.
  split; (split; [exact H0| split; [exact H1|]]).
  - intros i Hi. unfold mrd. rewrite (E (wa (a + Z.of_nat i))) by (rewrite wa_unsigned by lia; lia). exact (H2 i Hi).
  - intros i Hi. unfold wview. rewrite (E (wa (a + i))) by (rewrite wa_unsigned by lia; lia). exact (H3 i Hi).
Qed.

Lemma pg_u8arr_nil : forall (m : mem) a, 0 <= a < 2 ^ 64 -> u8arr usegs m a [].
Proof.
  intros m a Ha. split; (split; [lia| split; [cbn; lia|]]).
  - intros i Hi. cbn in Hi. lia.
  - intros i Hi. cbn in Hi. lia.
Qed.

Lemma pg_zlen_app : forall l1 l2 : list Z, zlen (l1 ++ l2) = zlen l1 + zlen l2.
Proof. intros l1 l2. unfold zlen. rewrite length_app. lia. Qed.

Lemma pg_zlen_firstn : forall (l : list Z) k, 0 <= k <= zlen l -> zlen (firstn (Z.to_nat k) l) = k.
Proof. intros l k Hk. unfold zlen in *. rewrite length_firstn. lia. Qed.

Section Gets.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Hypothesis Hs96 : 96 <= stack_of FGzgets.
Hypothesis Hsf : 96 + stack_of FGz_fetch <= stack_of FGzgets.
(* gz_skip has no [gz_fn] (the plain build inlines it): its stack budget is its own *)
Variable skip_stack : Z.
Hypothesis Hss : 96 + skip_stack <= stack_of FGzgets.
Hypothesis Hse : 96 + stack_of FGz_error <= stack_of FGzgets.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x3fae0 <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis zrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
Hypothesis zri_keeps : forall m m' S i, zri m S i ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
Hypothesis FETCHC :
  gz_fetch_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Hypothesis SKIPC :
  gz_skip_stmt_u gops gfuel skip_stack addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
(** 1.4: gzgets clears a pending `again` with gz_error(state, Z_OK, NULL) (0x192d0). *)
Hypothesis ERR : gz_error_stmt usegs gops gzio_pc_u stack_of addr env frame.

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).

Lemma pg_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM usegs x s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops x f) s Q ms.
Proof using gbind_mbind. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pg_implM_gret : forall {A} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof using gret_mret. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Lemma pg_implM_gunr : forall {A} s (Q : A -> St -> machine_state -> Prop) ms, implM usegs (gunr gops (A:=A)) s Q ms.
Proof using gunr_munr. intros A s Q ms. rewrite gunr_munr. apply implM_unr. Qed.

(* ------------------------------------------------------------------------- *)
(* A property of every result of a model computation                         *)
(* ------------------------------------------------------------------------- *)

Fixpoint pg_alv {N R : Type} (t : ITree.itree N R) (P : R -> Prop) : Prop :=
  match t with
  | ITree.Ret r => P r
  | ITree.Vis _ k => forall x, pg_alv (k x) P
  | ITree.Pick k => forall b, pg_alv (k b) P
  end.

Lemma pg_alv_bind : forall {N A B : Type} (t : ITree.itree N A) (f : A -> ITree.itree N B) (P1 : A -> Prop) (P2 : B -> Prop),
  pg_alv t P1 -> (forall a, P1 a -> pg_alv (f a) P2) -> pg_alv (@ITree.bind N A B t f) P2.
Proof using. intros N A B t f P1 P2. induction t as [r|n k IH|k IH]; cbn; intros H K; auto. Qed.

Definition pg_mall {A} (c : @M St A) (P : A -> Prop) : Prop :=
  forall s, pg_alv (c s) (fun e => match e with ITree.Exc.Ok p => P (fst p) | _ => True end).

Lemma pg_mall_ret : forall {A} (a : A) (P : A -> Prop), P a -> pg_mall (gret gops a) P.
Proof using gret_mret. intros A a P H s. rewrite gret_mret. exact H. Qed.

Lemma pg_mall_unr : forall {A} (P : A -> Prop), pg_mall (gunr gops (A:=A)) P.
Proof using gunr_munr. intros A P s. rewrite gunr_munr. exact I. Qed.

Lemma pg_mall_bind : forall {A B} (m : @M St A) (f : A -> @M St B) (P1 : A -> Prop) (P2 : B -> Prop),
  pg_mall m P1 -> (forall a, P1 a -> pg_mall (f a) P2) -> pg_mall (gbind gops m f) P2.
Proof using gbind_mbind.
  intros A B m f P1 P2 H K s. rewrite gbind_mbind. unfold mbind, ITree.ebind.
  eapply pg_alv_bind; [exact (H s)|]. intros [|[a s']] Ha; [exact I|]. exact (K a Ha s').
Qed.

Lemma pg_alv_true : forall {N R : Type} (t : ITree.itree N R), pg_alv t (fun _ => True).
Proof using. intros N R t. induction t; cbn; auto. Qed.

Lemma pg_mall_true : forall {A} (m : @M St A), pg_mall m (fun _ => True).
Proof using.
  intros A m s. pose proof (pg_alv_true (m s)) as H. revert H. generalize (m s). intros t _.
  induction t as [[|p]|n k IH|k IH]; cbn; auto.
Qed.

Lemma pg_mall_mono : forall {A} (m : @M St A) (P P' : A -> Prop), pg_mall m P -> (forall a, P a -> P' a) ->
  pg_mall m P'.
Proof using.
  intros A m P P' H K s. specialize (H s). revert H. generalize (m s). intros t.
  induction t as [[|p]|n k IH|k IH]; cbn; auto.
Qed.

Lemma pg_implM_mall : forall {A} (c : @M St A) s Q (P : A -> Prop) ms,
  implM usegs c s Q ms -> pg_mall c P -> implM usegs c s (fun a s' ms' => Q a s' ms' /\ P a) ms.
Proof using.
  intros A c s Q P ms H HP. specialize (HP s). unfold implM in *. revert ms H HP. generalize (c s). intros t.
  induction t as [r|n k IH|k IH]; intros ms H HP; cbn in *.
  - eapply evt_mono; [exact H|]. intros ms' H'. destruct r as [|[a s']]; cbn in *; [exact I|]. exact (conj H' HP).
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. apply IH; [apply Hk| apply HP].
  - destruct H as [bs H]. exists bs. apply IH; [exact H| apply HP].
Qed.

Definition pg_kc (c d : Z) (g : G) : Prop := x_pos (g_x g) = c /\ g_skip g = d.

Ltac pg_leaf := unfold pg_kc in *; cbn in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn in *; try (split; lia).

Ltac pg_P1 c d m :=
  match type of m with
  | @M St G => constr:(pg_kc c d)
  | @M St (G * Z)%type => constr:(fun r : G * Z => pg_kc c d (fst r))
  | @M St (G * Z * bool)%type => constr:(fun r : G * Z * bool => pg_kc c d (fst (fst r)))
  | @M St (G * list Z * Z)%type => constr:(fun r : G * list Z * Z => pg_kc c d (fst (fst r)))
  | @M St (G * list Z * bool)%type => constr:(fun r : G * list Z * bool => pg_kc c d (fst (fst r)))
  | @M St ?T => constr:(fun _ : T => True)
  end.

Ltac pg_known c d := fail.

Ltac pg_step c d :=
  cbv beta iota zeta;
  first
  [ solve [pg_known c d]
  | match goal with |- pg_mall (gret _ _) _ => apply pg_mall_ret; pg_leaf end
  | match goal with |- pg_mall (gunr _) _ => apply pg_mall_unr end
  | match goal with |- pg_mall (gbind _ ?m _) _ =>
      let P1 := pg_P1 c d m in
      apply (pg_mall_bind _ _ P1);
      [ first [ solve [pg_known c d] | solve [repeat pg_step c d] | apply pg_mall_true ]
      | let a := fresh "a" in let Ha := fresh "Ha" in intros a Ha;
        repeat match goal with p : (_ * _)%type |- _ => destruct p end; cbn [fst snd] in Ha ]
    end
  | match goal with |- pg_mall (if ?b then _ else _) _ => destruct b end
  | match goal with |- pg_mall (match (if ?b then _ else _) with _ => _ end) _ => destruct b end
  | match goal with |- pg_mall (match ?x with _ => _ end) _ => destruct x end ].

Ltac pg_walk c d := repeat pg_step c d.

Lemma pg_err_kc : forall c d g e msg, pg_kc c d g -> pg_mall (gz_error gops g e msg) (pg_kc c d).
Proof using gret_mret gbind_mbind gunr_munr.
  intros c d g e msg Hg. unfold gz_error. pg_walk c d.
Qed.

Ltac pg_known c d ::= first [ eapply pg_err_kc | match goal with IH : forall _ : G, _ |- _ => eapply IH end ];
  pg_leaf.

Lemma pg_loadl_kc : forall c d n g len acc, pg_kc c d g ->
  pg_mall (gz_load_loop gops n g len acc) (fun r : G * list Z * Z => pg_kc c d (fst (fst r))).
Proof using gret_mret gbind_mbind gunr_munr.
  ltac2:(KReplay.run1z_chk (kr_t_UPGets ()) [] "#$Nup%1p%2p'2g0000S10Q10g000NS11g000mQ!s-$1Np,3ptrp,2DSp,2ISO3S12!sS%2\S13Q10O1g003<S14f6f5f2O3g004OS15g005dS16Q16Q12Q!sT&O2S17Q10O2S18g006DS19g007XS1:p,2StO1!tE3p,4gopsf4f3f2f1O9Q18Q14f8f7g008bS1;!t0-Q1;Q!t1$f0O3O3S1<O3i201rpB0120O3pB1000i213accpB1121i223len!s3$2i231g!s1$3S1=i241n!sa$4!t3$0!t6,4f5f4!ui&9?!tc$!tf$7f6Q1<O3!t?%S1>O2Q15!sC$9Q!u\Cg00:XS1?!ub,>O3ei252Hg!sw$5!s+$1!s+$2!s+$3Q11Q1=!tm57f6!tm&;7S1@g00<QS1A!wX$0!wX/B!wX&CQ!w[$=0S1D!txDQ1BQ1Cg00><!uLG?L!sB3f3O4S1Eg00@Xg00A5f2g00ARS1FQ10f1O2O2g00B^O2S1GO7S1H!tB$!u4/!tH'Q1CO2f0g00CoS1I!u3FCg00E:S1J!s1&Zf1!{3$Fk!t3$0g00GJf1O1!v_$Gg!s<+HFS1K!tQ-f1f0O4O3n010!s#$2!|e%LO7S1Mi262x0i272bsn200112600012!s%%7S1Ni281x!x8$8S1OO9S1PQ1CQ1A!tA%!uY,8O2S1Qf0!uy3!s9$0Q1Qf1Q!urH8Q1K!|3%!s/$!|J+g00HfS1R!s_3g00J5S1!s-$SS1TO1f7O5f5O4g00K8S1UO4O7Q1JQ1Qg00KVS1VQ!x4$g00L3S1WQ10f6g00LPS1X!s>&oS1Yf2O1f1O3S1ZO3S1[O2f7O2!|7Gf:f8f7Q1[O9!ukaf8Q1[O4Q!u;%!x43\Q1\i291ki2:2p0n011290003001112:!s'$i2;1p!xL&;!xL$112912!v1,MOS1]g00MmS1^f!w1%O<S1_g00OZS1`!vM%f3O2Q1UO2O1O2!uMa!tI$2Q!t<+P7S1a!sl3Q1SQ!x=$5O5f5!ur3bf3!v6+Q!~pH2!#3G$QHS1c!sUFbg00RWS1dg00SfS1e!zG-THS1f!xtE0O6O2S1gO8!tL$!xw`0f4!{8$UXS1h!v6$O4O7i2<2g'!}V$<O9!vB-101i2=1e!xg&!s;$1112;1112=!#8L&i!#3f$V6S1jpB!vw%k!#8x%9f8!#8x/lQ1@!#6U$Q1HQ1O!s2$!s\&Q1kg00VR!s:$HO2!sB%!~i35!sb$NQ1kO3f1!sA-g00WlS1m!sF$L!ss%YES1ng00Y`S1o!}K%Z:S1pg00[GS1q!#7W39O4O1S1rf>O3Q!sY'\RS1s!sQ7S1tf=O3Q1jf6!sT%Q1pQ!s}6;O4O1f@O3S1u!sO'!sx5<O4!sJ%vg00]`Q1jei2>2H0!v\$>i2?1H!s1$?f1f0O2!w]$!wr%!wc%!vc$jeQ1jeO4!vI'M!vI$ei2@1l!sd$@i2A1z!s1$A!so-12;01!~7%A!sK$B2Ha!sL$Bi2C1!s1%CO8!s~'P!s~%!s2$j!#7r,!#>F$!s5+!#7t~Q!#7o4!~N+9O5f7!~;-JQ1QQ!#7[&Q!#7V$8Q!#7;$wO2f9!#7;I<f:f9Q1w!#7;c:Q1w!#7;;xQ1x!#708!#7'6S1y!uW']!#5f%Q1_Q!#6r'5!#6r,S1z!#6umQ!#6p=7O5f!uO4{f5!#6pUQ!#6kG{Q1dQ!#6#j6O4Q!#5z,!#5t8S1|!#5r8!#5U%<f;!#5U,!#4_$B!#5$58!|1~!|1=:O5f8!|1B9!|1&}O2f:!|1J=f;f:Q1}!|1d;Q1}!|1<~Q1~!|1M!wW&>f=!#:--!wZ$0!w@0!#4p'!#4j&!wD{<O5f:!wDB;Q1X!s4$Yf1O1f2O3O3S21O2f<!wRJ?f=f<Q21!wRd=Q21!wR;22Q22!wR9!w>&BfA!{o4m!vVY;O5f9!tX&S23!t/&Af@!xG04Q1nQ!#<[>;O4f?O3S25!sP$!#=S=<O4O1fAO3Q1vO2f8!sS@=!sS$BO3S26!tK=>O4S27!sM%8g00^<S29!s~@?!s~$DO3S2:!s~=?O4fCO3S2;!sG$0g00^Wg00_7S2<g00_cg00`O!s@%a8!s-&a!sS$!#5B%2g00bBS2=!sC%bkS2>Q1?O1O2O3Q!s=$Q1?O!#S|$cJ!sV$d6Q2<O1O3Q13!s0$g00dV!sg%e4Q10f2O2f1g00eR!xN$O4g00!}/$!sR$fNg00g2S2?!s8'g]S2@g00h<S2AQ2Ag00h\S2Bg00i<Q!sN&Q2@Q!sD$Q!s?%`!t@%jKS2C!tu$T!tl$jnQ!s6$g00kU!u[&!tO$l:O7S2Dg00lZQ2AO1Q2DO8g00m!t1-B!sj$m^f0f2g00nPQ1Jg00njS2EO2!wQ$Jg00oJf!u\$Q2EO3dg010!#7w$Uf1O3O4i2D4__ffpB212Di2E8__varmap!s8$Ei2F5__wit!s5$Fi2G4__x!#XR$Gi2H4__x!#XZ$HS2!#3#$0!xu%f0f1!#F&&f1f2!#[E&pB112G!s+$HS2Gf0fE!yq:@O4O1S2Hf2O3i2I7__arith!tX$IQ2FQ!sd$D!z-7@O4f1O3!sQ%O!}&$2:Q2;O2S2Ie!#F5$!#F0;!s/&!}5BQ!#^:8Q23!#5c$J!#H%&!{|<Q2J!~J%O2eQ14f@f?Q2JO3!#GJ&8!#5pJ23O7S2KQ24O3eg010US2L!#7Y<Q1Sf0O!#7^,M!#7^$S2NQ1J!s%$!tL%J!#9`%!#7uEAf?f>!t8&=!t802!t8$4!t8%O!#8=c?Q2O!#8=9!#6p%EfD!#6p/PO3f0f?!#<Q$!to$<!to01!to$!w|&Q!#6sB>!zS%R!#4}$SQ28Q2If;!sZ&2HfEO3S2T!#5a<AO4!sJ%UQ!#6YAB!yX$GO3S2V!sv=BO4fFO3S2W!{y+H!sw:C!sw$2!{~'!sV+G!s~7C!|Q6VQ2WO2!|NJS2X!s[$SQ28!{H&CfBf>O3eS2Y!{J,!ytF@!x'$2Q!#hO'DfC!xR0ZO3e!#=O?f>Q2Q!#=3'[Q2ZQ!tm%!~@W[!yB%\!vm$C!~@@\O4fB!~@+CfBQ2\!~@W[O7Q!u\$i2J1bn0112J01!#Ic$!wi$!}k0Q2N!#BcNM!#BcfM!}LACfB!wx0]O3!y^%;f0O1Q!#4^@h!#4^0^!#4^&_!#4^sh!#4^0`!#4^f`!v8;!#4IAh!#4I0aQ!|DYaO9Q!|/Ia!|/+b!|/ab!u$%c!|/Fc!|/5c!|/Wb!|/'!|&E_!|&O^!|&g^!xp<!{m1!u2$A010301!#Tb';!#O_/1Q2K!#NR8:!#Rp$2dO2f;!#NDI>f<f;Q2d!u[d<Q2d!#ND;eQ2e!#ND924!uw'@!s+$!#a/=!u}'y!#3X%=f<!#3X/f!#3X010Q1z!~~9!#\Th2!#\T@9O5f9!v$3g!#a1/!#\To2gQ1dQ!#l7+Q!#l2F2O6O2!#]-h8O!#]-E!x%&?f>!#S|00!#S|A!w:'1!w:A8O5f8!w:3h!#^q$UO4S2iQ2!#INBf8O4O1!#j]$!#BR:8O4f<O3!#5uB2g!sq$>!#5W?gO4f=O3O2f5!te@:!#EO$jf?O3Q25Q1^f5!v9&J!#7NCJQ12f0!vY?>O5f>!vY3k!#7gEk!#7g&f0Q29Q!#V\>=O4fAO3S2l!#EQ'CQ2Rf3!#Eh3BQ27!#F#+O4S2m!uZD!uR==O5S2n!#XO&!uB>n!to%O2eQ!t?%26Q2lO!#4l%J!{+'!#9K$!#G+Jo!#<4Zi!#<4$p!zNDQ2p!zO%!#<4%=f<Q2p!#<4ViO7Q20O3eQ1@!#4&Nh!#4&U1O6O2S2qO8S2r!#40f7!#406S2s!v1&O2Q20g011:!v?%!u&$2qQ!wgE2h!wIFh!wI5hO3eO!$6B$4f>f=f0O3!#Bc@1!#6E0S2t!#60%@f?!#;3/u!#4tB1!u%$?!#4t>1O4!#4J$!spA2!#WoCf2!#Wn&f0!sq@3O!#c8'!sq;4!}9%!#PH'!tlC6O!#b^%!sy=6!#b[$O2f;Q2TQ!#T#/r!#Sf$v!s6't!#SR$w!#SR,2jf6!#S9H:O4f5!#S91vQ2wO2ei2K2H!#^g$Ki2L2H!#_%$L!#3?<!#3eH!#3bZt!#3b$x!y<DQ2x!y=%!{?&?f>Q2x!#3bVtO7Q2uO3ei2M3Ha!uW%M!s+$!#}T&8!#AJM2rQ2sO9!#4]$!#Ik>|Q!#DI+Af0O1i2N1!$7x&N01!#uu,A!sZ'!#~d,1!#uY~!#uY;8O5!#@E'!#q;:7!#Ig%yO2f8!#IgI;f9f8Q2y!#Igc9Q2y!#Ig;zQ2z!#uYN!#~a=4!$6Ux!#>m>6O5f6!uI3{f4!#I0{!#~^o5!#HVF!#~[?;f:!#Hl/!|I%B!}`WC!sP$PQ1iO9Q1lO3e!sdSg012Q!sRFEQ1GO7!t76!{{EQ2>f5O1!$I-+l!uj'!$I$5i2O2I!$4\$O!s+$4f0O4!s0%i2P1d!s1$Pi2Q1c!s1$Qo").
Qed.

Ltac pg_known c d ::= first [ eapply pg_err_kc | eapply pg_loadl_kc |
  match goal with IH : forall _ : G, _ |- _ => eapply IH end ]; pg_leaf.

Lemma pg_avail_kc : forall c d g, pg_kc c d g ->
  pg_mall (gz_avail gops gfuel g) (fun r : G * Z => pg_kc c d (fst r)).
Proof using gret_mret gbind_mbind gunr_munr.
  ltac2:(KReplay.run1z (kr_t_UPGets ()) [] "#$;8p%1p%2p'2g0000S10Q10g001Np,3ptrp,2DSp,2ISO3S11g003<S12f2f1f0O3g00O<S13g013^g00OZS14g014;!se3f1O4S15g015HO2Q14Q!s3$6TO2O2O1S16g00E:S17Q17g004OS18g005dS19Q11Q10O2S1:!sD%7XS1;p,2StQ1:O2S1<f0g00CoS1=Q!s@&O1!tR3p,4gopsQ1:g00HFS1>!t#%f3g00UXS1?g00JSS1@O1O4O7Q17Q1<Q13Q!uK$7gS1A!uN43O4g00K8S1BO2O1Q!tOIQ!tJ,Q1BO4S1CO7S1Dg00=0S1E!sjF9!s%$1g002\S1FQ10O1O2S1G!vI&H!u^%6DS1I!suDp,5gfuelg00P7S1J!sM3Q1B!v+$1!v++94S1K!sG,g01:AS1L!v>7O3S1MQ!v>%g01;OS!yu5g01<^S1Og01=jS1P!sF%g01?8S1Q!s|82S1RQ1Bg01@DS1S!tH9f3O5f3n010!s#$2!{L%TO5S1Ug00A5S1Vg01ATS1W!uk5TO4Q1MO2S1Xg00d6S1Y!w-%9S1ZQ1H!wI$GQ10Q1<f0!wW%Q!wR&Q1<f1!yY'4f2Q1?Q!yp$2S1[!y=SQ!vP5Q1OQ!vF'Q!vA61!vA%\Q!wm/Q!wh68!wh%]f0O3f1O5S1^!tz+!{l$!tyQg01BbS1_!xP6D1S1`Q1B!xu$EAS1a!sK6FPS1bQ1]g00ARS1cQ10f!{7$dO2Q1^O5O5!|A$O7!xD01i201pi212g2i223gotn20011!xa$121!s%$2i232x0i241r!sE&3!sE'0124i251xpB0125S1eO9S1f!t41!s41!un$2f6f5g008bS1g!~4&0O3S1hO3!sq$4S1iO3f0g00WlS1j!~^0!y-,4S1k!sw&5f4Q!se/lg00YES1mg00Y`S1n!#7L$Z:S1og00[GS1p!xF42O4O1f4O3Q!sV'\RS1q!sN7f3O3Q1m!sO%Q1oQ!su63O4O1S1rf5O3S1s!sR'q!sO7S1tf!yk$uO2f1!s}@4!s}%vf6O3S1w!s}=5O4f6O3g00^<S1x!s{@6!uq$8O3S1y!sx=6O4S1zf7O3S1{Q!#;A&^Wg00_7S1|g00_cg00`O!s@%a8!s-&a!sS$!~,'g00bBS1}!sC%bkg00:XS1~O1O2O3Q!s?$Q1~O2!u3$cJO2Q1YQ1|O1O3Q1F!s0$g00dV!sg%e4!y,$O2f1g00eR!#3w$4g00f0!s2$g00fNg00g2S2!s8+g]S21g00h<S22Q22g00h\S23g00i<Q!sN&Q21Q!sD$Q!s?%`!t@%jKS24!ts$@!uD$jnQ!s6$g00kU!u[&!tO$l:O7S25g00lZQ22O1Q25O8g00m!t1-3!sj$m^f0f2g00nP!#=I$njS26O2!wT$7g00oJf!u\$Q26O3dg0106!tQ$Bf1O3O4i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!|?$9i2:4__x2!s4$:S27!xK%!xx%f0f1!{z'f1f2O3pB1000pB1129!s+$:S28f0f9!yt:7!zq$29f2O3i2;7__arith!tX$;Q27Q!sd$8!z177O4S2:f1O3!sT%O4!},$yQ1{O2ei2<2H0!u+$<i2=1H!s1$=f1f0O2n20!#4&&12!s/&!}jBQ!#4>&Q1kO3S2;!~p1!to6Q2;!~l%O2eQ12f4f3Q2;O3eO4Q18Q1:!#8\KkO7Q1lO3e!#>p$Q!#Aq52O4!#>T%S2<Q1!#BN$!t3%7!#<?%!#B'Q4!#8h%Q!#AxGH!sb$!#ASLQ!#ANC!#<ZC4O4O3S2=!un&!#=mU4O4O2S2>!tH$S!t/9f4O5f4!#A'12?O5Q1VQ!#@v52?O4Q2=!#4G%0O1O9!#@kN!#@\k!#@:D9!v^%@!#@:'2A!#@:^Q!#@54Q!#@0%Q!#@'4Q1bQ2@Q1dO2Q2A!#?o;!#?]6!#?R6!#?M$O9!#?977f6!#>@,O3f0Q!#>w%CQ1i!~V$sQ1u!s/$!#;{=4O4S2Bf5O3O2f2!#;z?5!#5+$Cf7O3S2DQ1{Q!#<T'29f9O3S2E!s6':f8O3S2F!#5D':!s|:8!s|%G!#6f$!#5w/9!u#78O4S2H!#5w22EQ2FO2e!#5q$!#5llCO3S2IO4O1f5!#5l?IO4f4!#5l'5f4Q2I!#5l/DQ1iO3eg00;7!#3`&ZQ1e!s2$2f6f5!tE'!|O'g!|k%f0O3O3S2JO3S2K!x]%Q1ig01Fmf5f4!#4'+UQ1X!}W'!xo1!ub>2?!uT$6!uT@?O4!y9+!xh&!#4|G7!}D%L!#4|'!#7i$!wDB7Q11f!#L@V9O4O2!#5N9!~w$f9O5f9!#5N2M!ux$;!ux@MO4f:!ux$0!{\-Gf:O3S2N!s6'H!{l%O!{%+;!{\:9!tA$3!{Y4:!{Y79O4!|+,O4S2P!vaD!vYT8!vY>8!vY$8O5S2Q!u-$:!vI@QO4f9!{q%!tx%2NQ2OO2ei2>1bn0112>01020101!uJ$>!}l>1!}lNU!}^E1U!}^41UO3eO!}J$2K!#:q,2f8f7Q2JO3!}y'!#;4,1!#;4~!#;4L;!|n%R!#;4+S!#;4~!#;45R!#;4%S!#;4c!#:v%:f9!#:v/i2?2HapB112?f1!wc,;f:!#6/9!uE$G!#I3$0O4O3O3O3!wv32f=f<!sgD0f2!sg,!xs+!#Z`:5!#OY+!xq~!xq2>!xq%T!xq,U!xq~!xq7T!xq&U!xqP!x]&?f>!x]0!xW&2!ws2@f?!wsC!u9'!sF%!xj%f5!x,,4f6!#_H,2V!#Jnf!w}:2>!w}DA!w}%Wf3!#H\$S2X!w}~!w}7WQ!#^y$3O2O2Q2X!x+<!wp&DfC!#EG9!{&BR!v'D@!v'%Yf2!#ef$S2Z!#^3,2[!tP&CfB!#^3-2\!#8`,rfB!#8F+tfA!#]E/vfC!sC+2BfBO3!#\d,2CfD!sa,z!s3%!#^$@DO4O1fF!#9_=fDO4fE!sp/2GfG!tS,HfF!tS$C!t6@F!t6$H!t6?GO4!sG%!#^-@!#U/$JO3S2]!ss=;O4fIO3S2^!#?w'K!sw:<!#Dd&!#@O1J!s~7<!#Dm$!#I#/]Q2^O2ei2@2H!#Y~$@i2A2H!#Z@$A!#I3<!#IYHS2_!#I\K2[O3S2`!uH$B!#@i?`O4fA!#>|'BfAQ2`!#XJU2[O7Q2\O3e!|Q4!}}TY!}}&2!}}%Z!}}+S2aQ2\Q!u~OaO3S2b!u~Fb!u~5b!u~Wa!u~'!#DD6!#7A-Q2V!#ox~!#ox%2!#Y1$c!#4_C?!#4_$df1O3f2O5S2e!#7d~!#7d5d!xe&1!xe%e!#7dBBfA!#7d/!#S0$?i2B1l!s1$Bi2C2g!|l%C!|f%i2D1g!#=R'1!#=R$D12Bf0O1!sf'E1z!s1$E!s+$0!}H-!s[-012E!s[/F1a!s1$FO8!xT'f!#R~$!xwE<!#a'S2!#a'~!#a'f2!ye%f!#a'@2c!#N^9!se$f2O5f2!#R92g!#`a<gO4Q2f!#`a~!#`aI2L!#F:+h!|U~!|U7L!#F:%h!#`;{l!{;G16!{;T1!vH1!$,_+!#jg61!#jg'!t6W!|K~!|Kf1!|K%i!|KA1\!|K:!se$f1O5f1!|K3j!|K=jO4Q2i!#j-~!#j-i6!v<%k!|q,l!|q~!|q7k!|q&l!|qz!#;574f3!#JI/mO3e!}$%g01HF!z^Lf1O7Q!sd$i2G2Hg!sv$G!s+$Di2H1d!s1$Hi2I1c!s1$Io").
Qed.

Ltac pg_known c d ::= first [ eapply pg_err_kc | eapply pg_loadl_kc | eapply pg_avail_kc |
  match goal with IH : forall _ : G, _ |- _ => eapply IH end ]; pg_leaf.

Lemma pg_look_kc : forall c d g, pg_kc c d g ->
  pg_mall (gz_look gops gfuel g) (fun r : G * Z => pg_kc c d (fst r)).
Proof using gret_mret gbind_mbind gunr_munr.
  ltac2:(KReplay.run1z_chk (kr_t_UPGets ()) [] "#'},p%1p%2p%3p%4p%5p%6p%7p'2g0000S10Q10g001Np,3ptrp,2DSp,2ISO3S11g003<S12f2f1f0O3g00;7S13g005dS14Q11Q10O2S15Q15g00E:S16g007XS17p,2StQ15O2S18g00OZS19g01AT!t;3f1O4g00K8S1:O2S1;g00=0S1<Q!sl&O1!sY3p,4gopsg01IVS1=!sE%O1!tU$1J8S1>!sbGKFS1?!t\7O6Q!s{/!tWE!sU05Q!tMILTS1@Q!tP62O4S1Ag00J5S1Bg00kUS1Cg00JSS1DO1O1S1EO2!tt2!s1&Q18f!s44!viG02\S1FQ10!vf'M1S1G!s_Df1!u975O4O7Q!su+!v`G!tI+Q!tDJ!vZ86O4S1HQ!v>$!tOPg00<QS1I!s:$!{>&J!v#%N!x=EO5S1KQ1JQ!sg,Q18f0g00CoS1L!uvF5g00HFS1M!|f%g01OMS!}Q5g01PZS1O!uj-0O3S1Pg01BbS1Q!sW6D1S1RQ1:O1g01EAS1S!sK3Q1:g01QhS1!}U4!w+79O4S1Ug01S8S1V!t@6TGS1W!s>%g00SfS1X!s4%f4O2S1Yf2O3S1Zg01UVS1[!tB5!sc&Q!s^+5O2S1\f3O3S1]f9O5!s$,Q1:!z,%!xTHh<S1^!xG%VdS1_!waFYO6S1`Q1^!{0I^!{'$!t#G!uS'6O2S1aO6S1b!t4L!}\%0QHS1c!sUF!xF6:Q!yD5Q!y?&Q!y:8Q!y5I;O4S1dQ!y05!xF-af4O3S1eQ!xlH7O2S1ff5O3S1gf;!xl/g01X0S1hQ1X!~N'g01YCO2S1iO8!vG$!}6HQ!}1'!}m$UXS1jQ1DO1O4O7i202g'pB0120S1kO9pB0000!s-,i212rii222isi231zn200112100021112!s'$3!sh$1O9i244outb!s6$4O9i253in!s5%5O9!y~qf1O6S1l!z~tf3O6S1m!zpPQ!zkFf6Q1hQ!x'%!w1+S1n!w4/62poi271on101126!w,'701!u[r0O6S1o!v[u2O6S1p!v[u5!v[6!vX/82pii291i!vX%8!vX'901!z=$6!sS$128O9!|GT1Q1:O4S1qO7S1rn010!s#$20100S1!sR%!#Df%Q18f0Q16Q18Q19f0Q!||'2S1t!tGW!}c'S1uO7S1v!t&%g013^S1wQ19g01Z\S1x!sv3f1O4!tL,!sO%[lS1y!sO9:O2S1zO2!w}I4!tu$6O2S1{!s1%!s['Q1{O2S1|g00MOS1}Q1z!tJ%94S1~!sq,g01:AS20!t\7S21O3S22!td%23!tdK5Q1{g01HFS24!sUDp,5gfuelf1O7S25!x31|!x3&|Q!w|K{!w|$!v$%ug00njS26!#=V$!sn$23!snUqQ!si'!s`Tg01]:S27O4O7S28!zr-000!s401S29i2:2x0i2;2gai2<2ra!#86%:00012112;12<i2=1x!|S$=S2:O9Q!s~0100!tR$!y1&!{o&!{}-1!s<&2!{mUf0O4S2;O7S2<g01]ZS2=!sY,!{v%^hS2>!s;-!yZ%?g01`3!t=GO6S2@Q2@!tlSg01a>S2A!sQ3!#ER$bPS2B!sA56!v2$9Q!}D62O4S2C!}p/:Q1B!s3$!x41g01c`S2D!sh3g01doS2EQ!#H44Q!#H/-g01f;!#6wD0O6O3S2Ff2O5O5S2G!#Er,i2>1d!yA&=0003001012>11122S2Hi2?4stopn0112?!z/'i2@1pi2A2g2i2B2r2!sh&@!z''A12BS2I!zB3@12?!z='J!#?4J!~7$!~=3!#7J,tQ!#6R&Q1w!}\$}g00O<S2K!#4f$gJS2L!#4T6Q1:O2O1g00KVS2MQ22!wn$C!s%$!#R-$2NO1S2OO2O2O2Q1r!t7'}!s%+g01hYS2P!sd%g01i6S2Q!sf+R!#7`&i[S2Sg01@DS2!#Vi7S2U!t_$Q1BQ2Q!s%,!sp%!s$%S2V!tW%9Q2SQ2U!yn'!s\/1C!s+'!u2$W!sd/X!sd2E!s_&WO1S2Y!sC$2M!sC&!u1%!v-'!sn'S2Z!sM%!}u1Q2?Q!}3XQ!}-8Q!}%7:Q!zy0!zt;!tPU!}77jgS2[Q!#QG:l3S2\!sA422g01mCS2]!sw6<^S2^g01=jS2_!sF%g01nSS2`!x|7!#3=$2UO3g01o`S2a!tX6f1!#P{3!#7v/!#3v0!s42S2b!}V3A12B!}V'cO9!sr?S2di2C2g1i2D2r1!sp3C12D!sp'e!w4$2f4f3g008bS2f!#L>&O3S2gO3S2hi2E1r!sX$ES2iQ2iQ1;!|{$6g004OS2j!#:4/!#^9v!#P@63O4S2k!#_^~!#_^%!#[}94O4!#[z$6S2l!#_=m!#]mU!tk57O4S2m!#_6~!#_6<8O4S2n!#_6UQ1J!tJ$!#^T6!#3AS!#=76P!#Wdh!#WM8Z!#W=7]!#Vx0!#\fM!#O~&!#\3Rb!#P-s!#[P~!#[P4=O4S2o!w%8!#[@8gf=!w%1!#R&=!#YY@!#YQ&!#YJ&S2p!w@O!#X}R!#XUu8!#XU62q!uw-!#XJ_!#WzR!#WRu7!uX8r!uX3!#WJo3!#WJ$2sO7S2t!#NV25Q12f6f5Q!#;v$u!#;q$O3f0Q13!#9eVAO6S2v!#:v~!#:v'2kQ!#rvs!#9>UH!#:H~!#:H%2m!#:1~!#:1~!#:1E!#6E4!zo$w!#:HO:!#:H~!#:H~!#:H~!#:H=<O4S2x!#:HO<!#:Hy!#:E~mQ!#6]+S2y!#9:~!#9:9n!#8+LS2z!#4y,g00V6S2{!u3'|!#7T%5f4Q2gO3!#LD&}g00VRS2~!#5]-2vO2!s60{!#7v4!#Ip<2!#671!#?1~!#mSG4O6Q!#>H-S30!x7c!x{,!wW5S31Q!w6+7f6!w6/32Q!w12l!w15!v\'!#Pm%!vk-0!s403!#9$yU!#:2~!#:2&w!#:2~!#:2~!#:2D!#I:9!#9s:=!#9s~!#9s~!#9s~!#9s=?O4S33!#9sO?!#9syS34!#9FP1!#Jc~!#JcF:!ut'S35!uw$S36!#8r%37!#MCjp!u^Rl!u^u9!#MC638!#<=>!#7X%:f9!#7X,O3f3!t2%!#7>A!#5~t2Q2wO7S39!#]a~!#]a$d!#J?~!#J?~!#J?W>O4S3:!#7JM!$6F,3O3S3;f>!#7Z~!#7Z5!$:~FfO6S3<!#8'~!#8'~!#8'%@O4S3=!#8'M!$:\38O2S3>f5O3S3?f@O5S3@!#8KuS3AO9S3B!x4O!$5/t!um,2O2O6S3C!#6It;!#6I7DO9S3E!#8~>5Q12f<f;!#F~/F!#6O-3!#4\-39Q3A!s7+!#L$'3G!sp&=f<!#\V$3H!ss'IQ2~!sX+39O2!se-!t+2!#6oH1@Q2x!#5b%S3J!#5e~!#5e~!#5e=!#Ao9!|T+\f2O3!|wAff4O3S3K!#B42!#5[S!{EG\O6!|Cu3>O6S3L!#6%~!#6%~!#6%%AO4!x:73K!#5~H9O2S3Mf6O3S3NfA!x8,S3O!#5~eS3PQ!}r+?f>!}r&Q!}r'R!}r0J!}r5!|]~!|]n!#:I73;Q!#9j0!|%Tb!{[vM!|YN!{X~!{X^B!{X:?!{XI:O2S3Sf7O3S3TfB!{X/U!{X^S3VQ1J!#:P'!{Y&Af@!#;?/W!{V$JQ1KO2!sU%!{=/!#Jq%!{Nx!uS%:O4S3XO7S3Y!yoN!#5{M!#@AT;O2S3Z!zT~!zT~!zT-D!zT:T!zTI<O2S3[f9O3S3\fDO!#<B/!zQ<S3]O9S3^!zW9!zB&DfC!zB0_O3f1!tV$g00WlS3`!xR$X!sU&EfD!sU0ag00YES3bg00Y`S3c!$o$$Z:S3dg00[GS3e!v+4BO4O1S3ffDO3S3gQ!s\'\RS3h!sT7S3ifCO3S3jQ3b!sU%Q3dQ!t%6C!t%%kfEO3!sO'h!sL7S3l!tM%mO2fA!sz@D!sz%nfFO3S3o!s}=EO4S3p!sM%qg00^<S3r!t%@F!t%%sfHO3S3t!t%=FO4fGO3S3u!}{$0g00^Wg00_7S3vg00_cg00`O!s@%a8!s-&a!sS$!$H^&g00bBS3w!sC%bkg00:XS3xO1O2O3Q!s?$Q3xO2O3g00cJ!sX$d6Q3vO1O3Q1F!s0$g00dV!si%e4Q10f2O2f1g00eRQ10O!$sB$f0!s2$g00fNg00g2S3y!s8'g]S3z!~-$^g00h\S3{g00i<Q!sI&Q!sD'Q!s?%`!t;%jKS3|!uF$D!tg$jnQ!s6&!$F3%2!tH$l:O7S3}g00lZS3~Q1^O1Q3}O8g00m!t2-{!sk$m^f0f2g00nPQ16Q26O2!wJ$6g00oJf!uS$Q26O3dg010!$Lj$:f1O3O4i2F4__ffpB212Fi2G8__varmap!s8$Gi2H5__wit!s5$Hi2I4__x!#ln$Ii2J4__x2!s4$JS40!xD%!xn%f0f1!z|'f1f2O3pB1000pB112I!s+$JS41f0fI!ym:G!ym$42f2O3i2K7__arith!tX$KQ40Q!sd$H!z#7GO4S43f1O3!sT%O4!}%$tQ3uO2ei2L2H0!u+$Li2M1!#M}$Mf1f0O!$L{$0!s#$!#3t$000!}fBQ!$AI&Q3XO3S44O4O1fD!}r>Q44O4fCO3O2e!#4n&44O3eO4!#;h%3YQ3aO3e!ti$9f0O!#;>$3!#:M+3]Q1^!#<{+3aQ2~!z-$LO2!s@%!sU,!#AmG[O6S45!#:B~!#:B~!#:B%E!#:B8!#:+'3Zf8O3S46!#:RH=O2f:O3fE!#:LAS47!wT0!#9^$GfF!#9^-48!wi&45!wi0!vh~!vh^F!#>+9\!vXI>O2f;O3fF!vX/S4!#h}'S4:Q1kQ12fHfGO2!vP&IfH!vP0;g011:S4<fHfGQ!sd'!~'+!}O,42fI!}#+43fHO3O2fE!#:V?H!}^$J!#<R>IO4!sG%!#;H@J!sp$LO3S4=!ss=JO4S4>fKO3S4?!#4o'M!sz:K!#5U$@!#69$!#5J/L!t+7KO4S4A!#5J24=Q4?O2!#3N$L!#5?b49!u_$H!#51?9!#=|$!#51%!w~%O3eO6!{P$!xR$f0O3Q!#Bs$1u!xi&KfJ!xi0B!#A\B1!v?%C!x0A1O4S4D!y3%!svA2!sv%EfK!sv?2O4S4FfJ!yv$0!sw@3!sw%GfL!sw?4O4S4H!sJ%!toAL!wC$NO3S4I!sv=LO4fMO3S4J!svC6!tn%KfO!tn?6O4S4LfN!ug$K!sw@N!to$PO3S4M!sw=OO4!sJ%N!|eC!z+$S4OfRO3S4P!sy=9O4S4QfQO3S4R!|5+S!s}::!s}%Sf6!|h4R!t+7:O4S4Tf5!|h2PQ4RO2ei2N2H!#A:$Ni2O2H!#AT$O!|t=!}Bi!#?['1uO3S4U!uK%V!{t@Q4UO4S4WfI!}V+JfIQ4U!#?a-1vQ4BO3ei2P3Ha6!tv$Pi2Q2a!}R%QO8!sP'!#>fK4:Q1kO9Q4;!t#$R3Ha5!ss$Ri2S2a!v]%S!t#Q^!t#$5Q47O9Q48!t#$T3Ha4!ss$Ti2U2a!wR%U!t#+3^!#B5,3f0O1i2V1s!#Pk%V01!#{k%!#Pk$!#WS61!#WSjO!#^nV!#uMM!#D#LS!#W@~!#W@~!#W@'C!#@:9N!#@:646fC!#V{I!#^N:!#:Q%CfB!$%x/ei2W3H!|5&W!z92!#piO3VO9Q3W!sy$X3H!|/&Xi2Y2a!#3F$Y!t#Q!#t,,JQ3PO9Q3R!t+$Z3H!|4&Zi2[1a!s1$[!|?,BQ3I!sO$\2p!tH%\!#KT$!#JzO~!s@%O1O6S4XQ!#_Q|1O2O6Q!$1X+S4Y!#Hg5;f:!#?R/Z!#Hg&XO2S4[!#MU23CQ3D!sm0!#w8%^Q3C!#IAWf<!#G-+\!#G-%>f=O2Q3RQ4<f>f=!sI'!#=\B<!#8G$]f>O3S4^!#;k<<O4S4_f=O3S4`!s|C=!s|%af?O3S4b!s|==O4S4c!tK%dO2f;!s}@>!s}%ef@O3S4f!s}=?O4S4g!sM%h!#>fB@!s|%ifBO3S4j!s|=@O4S4kfAO3S4l!#>3'C!s}:A!s}%m!#HP5B!t+7AO4S4n!#HP3jQ4l!#HPO4^Q4`!#=5%!xw$!#Gd-?f>!#Gd03W!#Lt,Cf@!#Lt+Df?!#E'-4EfA!sC,Ff@!#FA/4GfB!sD,H!s3%bQ3gQ!#c6-4K!#br,4LfD!sj$AQ3oQ3q!wm,4OfHO3S4!#bE&4QfGO3S4p!v_+IQ!#B^7HQ!#BG5oQ4p!v_'N!s+$!#B;m4V!vQ/Wf?!#AP'@f?!#AP43W!#>|&!#8-W!#AC$\!#AC$3R!sr'X!#7y13E!#6t$!#7>$!#791!#ASMXQ4YO9Q4ZO3e!$-8$7!#@q&@01!$=653Q!$C/R4Y!$/;7!tA$!u/$@!#8}1!$QnQ4X!$QI,S4q!#7t59f8!#7t/r!#7B%1l!#^H44XQ38!sj04ZQ!#8@/!#;k$5!#7;%<f;O2Q3IQ4<f<f;!$DE&!yV-Sf<O3S4s!s6'Tf;O3S4t!#6`B;!#3d$uf=!#N<>;O4S4vf<!|v$9!~y$dQ3rQ!#6:>>O4S4w!#7`$x!|i+A!tV:?!tV%y!#5<5@Q4g!#4}3fQ4x!#4}PsQ4t!|b&!va$!#4}-=f<!#4}1R!#4}/>!#4}-=!#4}1?!#4}->!#4}2!~5-H!s3%!#73%!#4}/C!#4}-B!sj$?Q3gQ3m!#4}/FO3S4z!s6'QfEO3S4{!vH+G!#4}8F!#4}6zQ4{!#4}~!vQ-Wf=!#4}'>f=!#4}5R!#4}0!#NA+36!#41,X!#5BV!|~,!#41&!#4}a1lQ4qO9Q4r!#4}L!$_V1!#GQP!$J6H2n!%%{~!%%{&U!$[M~!$[M~!$[MEx!$[MO!$j?1!$[M~!$[M~!$[Mx!$Nm9!$[6:>!#Rga!~&$!$n'a!$XSR!$i?E5O6Q!$Wj4!#@//!$iQ&!$X#/4rO3ei2]3H!#Sl%]!s+$!#SrQ!$lm231O9Q32!t%$^2H!#Si$^!#5]V!t$1vQ2zO9Q2}O3e!#</&!%#v&2!$4w$4|Q2}!#;z/4!#;z-3!#<?/Gf5!#?q>3O4S4}f4O3O2f1!sN'!#?:74!#?:$~f6!sw?5O4S50!sJ%!#<Y'Kf8O3S51!#='+7O3S52!#<B'9!tB:7!tB$53!#@V58!tL77O4S54!#@m251Q52!#p>k!#ez'4|O3S55O4O1!wH-!#ew555O4f3!#=K'4f3Q55!#=K/!#7]H4|O7S56!y3%i2_1bn0112_01!%CV$!uj$_!sz'sQ2iO3e!yl$h!%N#+2u!sG'!%U^/2!%PB&!%Cw/!sN$2f8f7!#^R/pB112^f1!sg'!#H}%!v7'2;O3S57O3Q19!%^n,2S58!%D/$!tP'6!#:TWf!%_&+4S59O7S5:!%P=+19Q!%__54!%__1!%U<64O4S5;Q1:O2S5<O!#?@I!%_R'|Q1}Q5<!t'$!%_;,Q!%_65!t8$=O3S5>!t=&?O2S5@!t@I5Q1{Q!%_4N4O7S5AQ2:!%4rJ!%]M-!w;-:O4S5BQ2!|t$CO7S5D!%eO15EQ2JO9S5F!uAL5Q5AQ2cO9S5G!%Ke>Q3IO3f0!#5j23!xz/HQ3F!#5R/;!#5o+}f:!#5o/~f<O3S5!#vs&4Hf!zt$JO2S5K!#5aA!~R$S5Lf!x2$M!#5,+!s6$NQ3bQ4bQ4d!#P=B8!sn%O!#LE,!#5'58O4S5Pf?O3S5QO2f<!t>'yfAO3S5RQ4l!#6k,ufCO3S5S!s6'vfBO3S5T!#68'DQ4]!#LF5CQ4_!#LF25SQ5T!#LF{!#6^A5HO3S5!#uZ$5V!x:-!#6a6UO4S5Wf:!#6d';f:Q5U!#6dU5HO7S5XQ3FO3e!#3X<3!#3XE3O4S5Y!~A&ZO2S5[!#5W8!#3oT!t?95O4S5\!t?$!#46F!sU$]O3S5^!sZ$O2!#40y5O7S5_Q2:O9S5`!#43\!$O1%5a!#43%bO7S5c!%B81!%bgQ5_Q!%Xi4!sB$!#Sf$2gO3S5d!#;B$S5e!%C$'!wW$5EQ2J!s2$!$e{%!#;K'f!u3%f0O3O3S5fO3S5g!sl'hQ3IQ5@!x|-{!xJ%!x|K!wIT6O7!#8Pa6!wC$!w@$!%]+1!%m|$!$^$$!u_%i!#>i&!vJ&!t}$!xp$Q5e!sT&>f=!sT$!v2'jg0211S5kf=f<f5Q3bQ!#6Z'50!#7U$!#[-0>O3S5mQ5NO2f!~{'53f?O3Q5Q!sf$RQ4h!sY-S!#j--TfAO3O2f>!s7'm!#\#$j!#6K,afEO3S5n!s6'cfDO3S5o!#[T-e!#6K5EQ4w!#6K3nQ5o!#6KqS5p!vF&5lO2S5qe!#_g&!#E7%15Q5d!#Cr,!#iy$2gO3!z4'!%v_,1Q29!#D52;12<!ww&BfA!ww-!#D5%]!#D5-CfBQ57O3Q!#Cp/!{A-!z:R59Q!%wX/5?!siUB!si$S5rO7S5sQ!#@B/!%vw3!u`&GfF!zY0t!#?a'!t$/H!t$&u!s\&FfE!s\0v!#?r/!#pr,}!$J#$!#?r,FO3S5w!s6'H!z4%x!#NR,5LfGO3S5y!sJ'!s6$!sj-mfIO3S5!#cU'nfHO3S5{!sI,5O!$2f,5P!$2N$f?!s7&3kfKO3S5|!s6'!#?o4DO4S5}!sM%~!tI-@fMO3S6!#e}'AfLO3S61!sI-]fN!uu,_fM!tI$J!t9'!#AS7MO4O1fOO3S62!tb=NO4!sJ%!#P~-yfQO3S64!s6'gfPO3S65!$7y,4if:!}l4QQ4kf9!}l164Q65O2ei2`2H!$3M$`i2a2H!xU%a!}xB!#Ak~!#Ak6!#9m&Q5uO3O3S66!ve$!$[{>Q66O4!#xD$eQ!$^H%66!#Ap+{!}&K5uO7Q5vO3e!#?cF3O4S67O3S68!#AX$69!#3:ha!#3:&!#>X/0!#:D'HfG!#4u/!~8+5rQ5tQ3bQ5wQ5x!s/$!|}'50fF!zr$!zI'4K!$Fp,54!s3%!wj+ffJO3S6:!s6'i!}S$6;!{x-O!$E%,4Q!$Dj%@!sW'n!|Q%!#Ia&3p!s6%=Q3bQ4IQ!$CN-4a!$C2,4c!$Bs'4MQ!$B+-4ifRO3S6!#;4'k!|3%!$K;+SQ4m!{{6RQ4n!{{4>Q6!$J`'`!{o~!{o4S6@!{rVr!{r%A!{r$F!{r@AO4fE!{r+FfEQ6A!{r/5sQ5t!#`'&{Q5CQ5tQ!tcXC!tc%B!tcFB!tc5B!tc0D!tc%!#[V;!|]&Q6!#D-T2s!&4aZ2s!#D[%S6C!}@25v!t|G58!#F+\2!#Uo,6D!#?,0!#4LE2O4S6EO3S6F!#4L%G!tZT4|!vX[4|!vX+H!#@=EEfD!#5$/!}N%]i2b2z!|f%!&H~$C!|f%i2c1g!#Cn%@01!#Cn$c!$Fz%!sa%!s+$!#i?&{Q5`Q5j!{[-bQ5jQ!#EQ$!{[Rb!{[%I!{[$!$%\>Q6IO4!$%Z$!#FR&Q6I!{[0c!tc%!y]>5EQ5hO3e!s2$g!&:g+5i!#d3,!yN%8f1Q!&4N8Q3W!#Fj-!sU%!#G4$!uW5!x1'!w0$4O3O3O3!#HM/DfC!s]?0f2!s]+2!#e~5!ty%5Q2<Q2H!&7&0!x@+!u2&A12B!sg$!#38$!$/t,6J!uG+2!th,GfF!th>Q2;f5!uH,!#fBb3!u^$7!&3<4!&>--!#>]$K!&3N~!s<$!&=Q&5;!&=:E!&2|5Q!&=082Ff4O5O5S6L!#zu,!wm&!&4T3!x;1!x#&JfI!x#0MO3f6!#rv3f1O4S6NQ4!#?G-E!#@/,4F!#JL1G!$dH-}!$dH%!#I7'~!#JG-0!#@Z$OQ3bQ6<Q!#Ip-53!#Ip$!$Y|&54fL!sp$B!~5's!#In-3fNO3S6QQ3bQ4MQ6!t_/ufQ!sO,vfP!sm$M!#3d>fPO4O1fR!#3J=fQO4!#A+$R!#A?,efTO3S6!#dO'wfSO3S6!#dO+UQ4y!#A?5TQ4g!#A?3SQ6TO2S6U!#AB~!#AB9!#6}K6!w>$VO!$e~C6V!$e~36V!#drU6NO7S6W!$Zy$!~22EO3S6X!~W0O2S6Y!~i1!t=%!~|2f0!~i~!~i2\!~is!$oS$6Z!~i+S6[O7S6\!~o;Q4BO3f0g009?S6]!vv$MO2!v9'@Q6MO3eS6^!t6$Q!sH%!#3=$LfK!#3=/_!s]0_O3ei2d2d!y~%df0O!%/?$!#3_%6[Q6_!~D-LfKO3Q!~`%!|B&K!$i6,4!sF$O2f3Q!~h,PfM!#3w/2!#TT$`Q!~]%!s<&SfP!sm,TfO!sm$!$qW@!#>x$!#33,>!s3%!{q@fQ!s\$!~F$aQ6RQ6UfP!sW@S!sW$U!#3c>TO4!sG%!#3`'mfWO3S6!uU+nfVO3S6c!#3I'XQ3f!#3`5WQ3i!#3`3bQ6c!#My~!#My;!#3]L[O3S6d!vH$!$p->Q6d!$v1$!#3]%KfJQ6d!#3]-6\!zT%!ti$9f0O!#@[&c01030111!{{&9!vA$A!~}9Q6X!~~~!~~2Y!~~s3!~~%e!#>iES6f!#6Y$!#Fy0!#Bq/6Q6WQ6f!#?<1!s\$!w+$!#IY$!#J6/!#J1E_!s+$@!sV9@12_!#Ja95Q5F!$Dj$!#l}&!#~6%Q3IQ3IQ5kf<f;f!#jF$IQ5JQ5qf2Q5m!#3V&4!$FA$!$K2%!#3I,O!$Wg-Q!$Wg%=Q!$[8'4n!#lb$!}[+]fDO3S6!%<K%Q4_fCO3S6h!#l&-a!#lA5DQ4c!#lA26gQ6h!#{fr5K!$M,'4!#l3'3H!#J#+3Q!#J97!&N|8!#L+1!#Ic&BfA!#kp5!#IF+!$/y-5?Q1}Q2KQ19Q!&Y-54!&Y-'Q2MQ5>Q!&Xl+!}=I5BO7S6i!t?'!&Y@+Q2P!sv$!&Y%$Q2SQ!&Xw54O4S6j!#{:$!&X[/6j!&X[,!&X7/6j!&X7$!&X//6j!t7%!&Wu$S6k!#Kb@5=O3!&X/~!&X/%!#>n,!&X/~SQ!&X&:Q!&W}55>Q!&Wx4Q2^Q!&Wn&Q!&Wi54!&Wi&6jO3Q!&Wd84!$I;3!#},0S6l!#XO0!#X]16J!$2B,5HQ3a!#30,G!%<,,4}!#x:$!sC+~fEO3S6!#3v&4H!#3+$n!#q90FO3S6!$cG'!s6&!#XU,4i!#N3-k!#N305O!#g+$q!s6'PfHO3S6rO2f>Q!#gS+l!#N<$!%0v%!t'-]!#B2$!#4e&!#N%$IQ!%+#>MO4!#N@$!#p&,PO3S6!$]1'g!#Bw$t!#ok-!#p&6P!#p&6sQ6t!#@2~!#@2E5V!xE-5W!%A71!$1x05X!$~$$Q1wQ69!#5'?3!#5'/68!#5''S6u!#6/7!#5BJa!#bd%!#5?4^!#5?A5O4S6v!#5?6v!#5?;v!#5?6v!#5?-!#5<A]O3S6w!&fH~!&fH&!#AaM6!#3'2!#A^;x!#5q~!#5q7^!#5qU5!#5q'v!#5q;!$X-2S6yO7S6z!#5w0!#5f148!#5f-BQ6J!}m$mQ6n!s/$!#4y&50!#5U${!#u80GO3S6!#~O&54!#4}&5zQ!$#>-4!$#>-4Q!$#>$S6}f?Q5|!#[v%60Q!#~N/a!#[^-c!#~N$S6~fJQ62Q!#}b/ifQO3S7!#]2'kfPO3S71!#tN-m!#}b8!#te370Q71!#Mj~!#Mjd5BO3S72!#}KD72!#}K372!#Mj/iQ6JO3eQ6k!#4_7!~V@!#ox56O4S73!#A'~!#A''!~jO7!~jJ!~g~!~g8!#sg/!vV%!~vT6!&rT'T!sB8!#32:6!#A}A!u^$!#`m$!#[l,74O3f0Q6wQ!#_s~!#_sN!xxQ8!#5v075O7S76!x~<4;!ue%]Q15Q74!#^`-74O3e!t'$Q6!$_z$!#^b375Q6MQ3bQ6qQ6rQ6}f6!#4P&SfKO3S77!s6'v!#Xk$!#]7@EO4O1S78fMO3Q6=Q6~fCQ6`!~^<fH!$4g$!s~CO!#^m'4N!#6~,mfRO3S79!s6'n!#6d$:O2S7;fNQ6a!tH=RO4fS!#E&-3nfUO3S7!$-+&5}fTO3S7=!#73'VQ78!#7J5UQ3p!#7J3<Q7=!#7J~!#7Jd75O3S7>!vx$I!#7J?>O4!#pj$eQ!%W/%7>!#7J-76!#fC$!ti$!#^6L6x!%Er$!#f-&yQ48!#=f%6{!s/$|Q6p!$FS0HO3Q6r!sC$:Q!$3P$!za,T!$3F'6<Q!$3+8e!$3+-w!$3+479Q7:!$2j,!#co7R!#co27;!#cg~!#cgcyO3S7?!$0oD7?!$0o37?!#<{/z!wx%!$eG=6l!#=F$!$ej>6Q18Q6uQ2t!#Jb868!#JbA3O4S7@!#Jb57@!#Jb:7@!#Jb57@!#Jb?!#}J~!#}J%:Q!#|DG!#>5~!#>5668!#=~U3!#=~&7@!#=j;3!#=jA!#Ip13a!yaG!$5wJ5Q6DO7S7A!#aK+6G!#SF?2!#SF0F!#aK+56!zz:F!zzB2O4S7B!zz7B!zz<B!zz7B!zzAX!zz~!zz+e!zz~!zz\F!zzV2!zz+B!zz<2!zzP!{03_!#nq`!#nA,G!#nA$!{}E[!$qrWZQ69O!$d1z3O7S7C!$_i$!$AE/!$c9U7C!$c963F!#39I!~e/!$iS82!$iS22C!}n$S7DO!$unW7DQ6G!vz|2O7S7E!vz&H!vzbEQ!'@xB!%:W,!#J|$3i2e2g!#@L$e!{?F!%+VW!$+J$sQ2eO9!$}q%!sd$g022J!vJM1O7!sd%i2f2H!$h_$f!s+$c!s+$>i2g1!s1%go").
Qed.

Lemma pg_decl_kc : forall c d n g user acc had rp, pg_kc c d g ->
  pg_mall (gz_decomp_loop gops gfuel n g user acc had rp) (fun r : G * list Z * Z => pg_kc c d (fst (fst r))).
Proof using gret_mret gbind_mbind gunr_munr.
  ltac2:(KReplay.run1z (kr_t_UPGets ()) [] "#,S,p%1p%2p%3p%4p%5p%6p'2g0000S10Q10g000NS11g000mQ!s-$1Np,3ptrp,2DSp,2ISO3S12g00E:S13g002\S14Q10O1Q!sk'3<S15f8f7f4O3g004OS16g005dS17Q17Q12Q!sZ&O2S18Q10O2S19g023YS1:g007XS1;p,2StO1!tP3p,4gopsp,5gfuelf6f5f4f3f2f1O<Q19Q15f:f9g008bS1<!t<-Q1<Q!t=$f0O3O3S1=O3i201rpB0120O3pB1000i212rppB1121i223had!s3$2i233acc!s3$3i244user!s4$4i251g!s1$5S1>i261n!s{$6!tM$3Q!vB0Q15f7f6!v=&9?S1?!u-$!u1$9f8Q1=O3!tb%S1@O2Q16!sC$:Q!v3Kg00:XS1A!v91@O3ei272Hg!t'$7!s+$1!s+$2!s+$!tC%4!s+$5Q11Q1>!u6;9f8!u6&;7S1B!xE'!x8$C!t|$3!t|'Q1CO2S1Dg00OZS1Eg0194S1F!u4,g01:AS1G!uL3f5O4S1H!t5$K8S1IO2S1Jg01HFS1K!v+Lf5O7g00CoS1L!s[DQ1Cg00HFS1M!uH%f5Q1IO4O7n010!s#$2!|B%NQ1C!un+!uc,9O2S1Of0!ux$OQ1Ef0g00UXS1Pg00JSS1Q!{_%RQ!t]H9Q1M!zu%Q!ta&!wR%f1f6O4g014;S1S!vY41O4S1TO4O7!tW+Q!w:/Q!w56!sZ$UO3Q!w0%Vg00=0S1W!ttF2!xb32O2S1XQ!x]$gJS1Y!t<7!t7$g00QHS1Z!t4Df1g016TS1[g00SfS1\!v&'g024oO2S1]O8!vtI2f1!x@5^!u>$!w[`0f7O4f5O4O7i282g'!|[$8O9g01]ZS1_!wH/Og01^hS1`!s;/UO3S1ag01`3!tWGO6S1bQ1bQ!wmH7!s%+!t<&!}g$c!#76-d!s;&eg01IVS1f!sC+1S1gO2S1hQ19g026IS1i!w{E0g01@DS1j!xo42O4g027ZS1k!zVA2O4S1lO3O8S1mQ1h!u8$eQ1gQ!|w%7Q!u+$Q1Of1!s4$!uG+!s9'!ud'!sI,!#8d,O!zw$8fA!x:1g028hS1n!t]3g00A5S1oQ!u,Bg02:8S1p!uE40g01OMS1q!sX51PZS1!|313S1sf;O5O5S1tO!#6r$ARS1uQ10f!|t$vO2Q1tO5S1wg00L3S1xQ10f@f2O3O4!uK4;JS1y!w&5!si&zf@O4n01124!|#$10!#4x%g013^S1{Q1Ef6g02<YS1|O2!s5'=oS1}O!t^$~Q!#39M!~UE!tM$2g00KVS20!w<2UO3S21fAO2g01bPS22!sl3Q1If1O5S23f1!~O224Q1|Q!#3M/?BO2S25O8!~ig1O4S26f7O4O!#<[$8S27O9!#8h+6g01X0S28O2S29!vUr24Q28!uT01YCO2S2:O8Q!tV42@]S2;O2S2<!s>+g01[lS2=!vq424O4g00J5S2>Q!#:n$!vKag01c`S2?!|R6B1S2@g00HfS2A!tX5!tN%g01EAS2B!xk6Q24O5O5O5f0O4g015HS2C!#;^$!w5t;!w5-Q!#68+!y%+8f0g02C=S2Di294zmsgi2:1mn10112900021012:00O2S2E!wn&!zt-101!}D'0MOS2Fg00O<S2GQ1E!#4>B!w|$!#=s%O1Q!sZ$!xh$DSS2HO2O1S2IO2!#E>NfFQ24fCf0fAf6O<!xraQ24f0O4f6!#BK31!ux1!s4?i2;1xi2<2g3i2=4acc'n200112;00012112<12=i2>2p1i2?3is'i2@4used!sO&>!sO'?12@i2A2p0i2B4outb!sH&A!sH'>12Bi2C1pi2D2rc!sE&C!sE'A12Di2E2x0!s@&E!s@'C129!~p$;O9i2F1di2G2is!ty-3001012F1112G!uh<001i2H2g1i2I2r1!t53H12I!t5%S2JQ1CQ15f;f:Q!#M,%0f0O3S2KO3S2L!#K7%2M!#KO%!sN$!#KO+2NQ1J!z:$3Q16!sr$3Q1Df0Q!#HXN7O7!y;IC!y2'0f7!#HN7!uD&=f<Q!u7%O!#O+&!|r$11f;f:f6g00YES2Pg00Y`S2Q!#QY$Z:S2Rg00[GS2!#Ga46O4O1S2Tf;O3S2UQ!s\'\RS2V!sT7S2Wf:O3S2XQ2P!sU%Q2RQ!t%67!t%%Yf<O3!sO'V!sL7f;O3O2f1!st@8!st%Zf=!st?9O4f=O3g00^<S2[!sx@:!sx%\f?O3S2]!s{=:O4S2^f>O3S2_Q!#UQ&^Wg00_7S2`g00_cg00`O!s@%a8!s-&a!sS$P!#9+%g00bBS2a!sC%bkS2bQ1AO1O2O3Q!s=$Q1AO2!u4$cJ!sV$d6Q2`O1O3Q14!s0$g00dV!sg%e4!#AK%f1g00eR!#F6$4g00f0!#9^%0fNg00g2S2c!s8'g]S2dg00h<S2eQ2eg00h\S2fg00i<Q!sN&Q2dQ!sD$Q!s?%`!t@%jKS2g!tu$Q!tl$jnQ!s6$g00kU!u[&!tO$l:O7S2hg00lZQ2eO1Q2hO8g00m!t1-f!sj$m^f0f2g00nPQ13g00njS2iO2!wT$3g00oJf!u\$Q2iO3dg0106!tQ$If1O3O4i2J4__ffpB212Ji2K8__varmap!s8$Ki2L5__wit!s5$Li2M4__x!#U_$Mi2N4__x!#Ug$NS2j!xK%!xx%f0f1!z%'f1f2!#Y%&pB112M!s+$NS2kf0f@!yw:;!yw%lf2O3i2O7__arith!tX$OQ2jQ!sd$?!z17;O4S2mf1O3!sT%O4!||$]Q2_O2ei2P2H0!u+$Pi2Q1H!s1$Qf1f0O2n20!#3C&12!s/&S2n!sf$UQ2XO2e!#5I%f6O3eO4!#59&!#51M6O7!#4B%<f;Q2K!#68+oO3eg00WlS2p!#50/6Q1IO4S2qQ2oQ!t]&!}S=!#7\'Q2qO3S2rO4O1f;!~Y>Q2rO4f:O3!uV,Q2r!uW0!#72H2qO7Q!u>$i2R1bn0112R01!#:,$!wT$R!sw'NQ2MO3e!s\$L!#Xm+2O!#]\&!#Y#'Of!#@Z%Q!#XYe9O4Q!#X=0V!#CfN!#UPg:O4f8!#Ib+O9Q!#UE1Q1aQ!#T[Mh!t<$!#RO}D!#B_11wQ!#PI$C!#PI6Q1zfC!#P&8Q!#OZxQ20Q21fDO2Q!#N|6sQ1|Q25!#L<0!#M]tsQ28Q!#MK2!#M<,Q!#M76sO4Q!#M2iQ!#M,4Q2@Q!#L{<Q!#Lv9s!#Lv+Q!#LqxsQ2;Q!#K~?Q2FQ!#KtIs!#Kt/!#K`RIQ2sfFf0fD!#K`fs!#K`d!#KM6!#K86!#K&6!#Jw6!#Jq>!#JfV!#JZ6!#J%%?f>!#J%,O3i2S2HapB112Sf1!#7v&5f@f?!#:C+!#;+'1f0O4O3O3Q1Ef1!#D&+S2t!#Jn,!|g&f0!#7,a4f<O4Q!#j/54O4!#j+P4O4S2u!zA&Q!#i|PX!t/$Y!sz7!#j{$2v!|`Gf4Q1[Q!#iLN!#nf42w!#:zf=O4f;!#]^-xO9S2y!#;$4!#iB-2uO3S2z!#;:T!#g}FQ!#gx55O4!#3^1HO3O8!#<0|G!#;i2!#gT3Q!#gODQ!#gJ6Q!#gE4Q1sf>O5O5S2{!#5r$vO2Q2{O5!#=M%F!#=M8!#fk62{O5fF!#=d~!#=d:G!#=d9|!#=d~!#=d+|!#=dV|!#=d~!#=dY|!#=d~!vI'!#=dl|!#=d_LQ2|fIf0fG!#=df|!#=d~!#=d~!#=d0S2}!#=g>!#=S%DfC!#`V/~O3f0Q2p!#8==3f;!#<283O4O4S30!t%&CfB!t%/31!#^=B3O4O1S32fB!#]G>3O4fAO3!ssC4O4O1fC!sp?!t|$3fB!#_2E5!st$DO3S34!sO'W!s6%5!tXCA!sb$F!tX?AO4fE!uJ0ZfG!sW?8O4fFO3S36O2f<!tM@C!tM$HO3S37!sw=DO4fHO3Q!#a8+lfJO3S38!s6'mfIO3S39!#Y}'K!t?:<!x5%:f6!#Z&&!sY+J!tI7<O4f5!#ZU038Q39O2ei2T2H!#\[$Ti2U2H!#\u$U!#ZV<!#[%$!#Z|B!#YBI!#;i&!$8#%Q3!$8$$3;!vq$!zd?Q3;!ze%!#YR%BfAQ3;!#YR+9!#4SJ30O7Q31O3e!#EkF3O4S3<!$0q&3=!#Gh8!#F&g5!#F&%!#F#G5!#F#&S3>!#F&J5O7S3?!#>F0!#F&f>O4!za$!#Y~=!$0@/HO3!#Ey~!#Ey06!#Ey3G!sJ7!#F5~8fH!#F5~!#F56?O5O5S3@!#F5+3@!#F5'G!#F5L3@O5fG!#F5~!#F5:H!#F583A!#F5~!#F5'3A!#F5U3A!#F5~!#F5X3A!#F5~!vI'!#F5k3A!#F5_MQ3AfJf0fH!#F5e3A!#\s~!#\s~!#\s>!#Dy%EfD!#Dy/BO3f0Q1B!xg&2wQ2x!#EI%O2S3CQ2~Q2v!#;D,!$K,$Xf0!#:MG6!#YNR6!$#f4!u'$O2!$#W$11:S3DfDfC!#;Q&Q2PQ!#Dy+!#AK45O4fCO3S3E!#@:,TfEO3Q35O2f!#?a'YfFO3Q36!sw$!#Cg=CO4!#E%$!st+\!#CW$F!s6'^!#DS$GO2f>!#E$?EO4O1fJ!#Ev>FO4!sG%!$#7@=!#DY$HfLO3S3I!sv==O4S3JfKO3S3K!#D}'M!s}:>!s}%L!#EX5L!t+7>O4S3M!#E[3IQ3KO2e!#EU$!#EOl34Q3E!#DF%!y$$O3eS3NO6!zh&3>!s@&O2S3OO3eQ2pQ12f5Q3OQ3N!#Dp%2Q3?Q!sE$!#vn%!|@&!#vn,2Q2wQ3CO3e!{g$!t<%0O3!#OE@1!#AX&S3P!}5&FfE!}50Q!#LaB1!wG%R!#LC$!xC;1O4S3SfD!#O3D2!sv%T!#M\@2O4S3UfEO3O2f!$#z%Q32!#M`,33!{j'3FQ3G!|i0!{6-WfI!sj$!#Lj&3:fKO3Q3K!tvCH!|$$M!ts?HO4fL!}>2N!sW,^fM!tI$C!t6@J!v-%VfO!t9?KO4S3W!sJ%!}>'3HfQO3S3X!s6'JfPO3S3Y!|0+RQ3Lf:!|G4QQ3Mf9!|02XQ3YO2ei2V2H!$Zw$Vi2W2H!y@%W!|<BT!#O3~!#O3DP!#O3$Z!wz$!zg?Q3ZO4fD!#O3'EfDQ3Z!#O3VPO7Q3QO3ei2X3Ha!uW%Xi2Y1a!s1$YO8!sx&2yQ2~!~Z$z!#Kf/O2!#Ku1!tN%!#L00f0!#Kx~!#Kx07!#KxE7!#Kx$S3[!#K{|I!#K{~!#K{6@!#K{$\!#K{,\!#K{'H!#K{M\O5fH!#K{~!#K{:I!#K{9]!#K{~!#K{+]!#K{V]!#K{~!#K{Y]!#K{~!vI'!#K{l]!#K{_NQ3]fKf0fI!#K{f]!#K{~!#K{rS3^O9S3_!#L%:Q3Q!#K^$?Q19Q3B!$pj+bQ3BO3e!v9$Q!$qF-GfF!#B8/`!sZ0`O3ei2Z2d!#8w$Zf0O1!xF&B!#7^%3[Q3^Q1hg00V6S3apB0000Q3`g00VRQ1hQ3[O2!s-$a!#6x,!$;s'!#7/tK!#7/~!#7/6B!#7/$b!#7/,b!#7/'J!#7/MbO5fJ!#7/~!#7/:K!#7/9c!#7/~!#7/+c!#7/Vc!#7/~!#7/Yc!#7/~!vI'!#7/lc!#7/_PQ3cfMf0fK!#7/fc!#7/~!#7/l!#65%JfI!$9%/f1!#4x&!#4s'!#58'!#5&&0!#5&]M!#5&~!#5&6D!#5&$d!#5&,d!#5&'L!#5&MdO5fL!#5&~!#5&:M!#5&9e!#5&~!#5&+e!#5&Ve!#5&~!#5&Ye!#5&~!vI'!$mpB9f0Q2D!$m^6!#5`he!#5`_RQ3efOf0fM!#5`fe!#5`~!#5`X!#5L%NfM!#5L3!#54$!#5/0!#5Q'!#5C/0!#5CJO!#5C~!#5C6F!#5C$f!#5C,f!#5C'N!#5CMfO5fN!#5C:{Q1Ef7Q!%#<&7Q!%#7$!#5Y}O!#5Y9g!#5Y'1!#3lT26!$[L-S3h!$|X-7Q28!uIt3g!#6J'!t<4;O2!#6Q@g!#6Q~!#6QYg!#6Q~!vP'!#6QB;!#6Q>3h!#6Qcg!$||47Q!$|w$!#6]QTQ3gfQf0fOf7!#6]dgf0O4!%-3$!#6]~!#6]:!#6I%RfQ!#6I3!#6+,!#6#,!#6K%!s7,!#Dx&!#685Q!#68~!#686H!#68$i!xZ%uQ10f3O2O2Q3i!#6?'Pf3!#6?H3!s\$fP!#6??9!#6?'9!#6?~!#6?$Q!#6?9j!#6?a:!#6?-k!#5%-9Q28O2S3l!~psj!#6B+!t?3;O2S3m!#6E@j!#6E~!#6EYj!#6E~!vS'!#6EB=!#6E;S3n!w4&!#6Haj!#6H49!#6H%S3o!#6KQVQ3jfSf0fQf9!#6Kdjf0O4f9!#6K~!#6K&!#67%VfU!#671!vW&!#3,$!$w'-!#5t20!#5tz1!#5t7!sH/2O3fJ!#6&$p!#6&,5!#6&$pO5S3q!#6,%Rf5O3S3r!#60F5!sb&sfR!#63?;!#63';!#63~!#63$S!#639t!#63a!$Fr,S3u!#4r-;!#ELwt!#60+!t<3;O2S3v!#60@t!#60~!#60Yt!#60~!vS'!#60B?!#60=w!w4&!#60at!#604;!#60'x!#60QXQ3tf2f0fSf;!#60dtf0!$n&&!#60n!#5t%ZfY!#r,/yO3fR!~c&8!~c+8!~c&S3z!vy$!$Sg]!~zO!#6XC!#76j2!#76C3O3fK!#76${!#76,6O2S3|O2Q3{O5S3}O4O3fRO2Q!%S>7Q3}O5Q3}!#5?2~!#5?^!yE0f0!#8c%Tf7O3S40!$tU141!#4G-:!#Dj$4!#5`s~!#5`&S43Q41O9S44!tE0;O2S45!#5f@~!#5f~!#5fY~!#5f$!w'&Sf6O3S46!#5s{~!#5sD>!#5s<47O8!wD$!#5sa~!#5s4:!#5s&48!#5sQW!uL$iQ46fRf:!#5ud~Q46O4!#M7$!#5Z>S49!sE?!#5e%[fZ!#5e-4:!$N50!#4lo3qO4O3!#PA$!#348qO5Q3q!#3414;!#34&S4<!#37f!v^,!#3'&=Q15fYfXO2S4>Q3yQ3DfYfXQ!tI'!$?f+3VfYO3S4?!$Br<JO4fXO3S4@!$@EC!vX+!#7kCfK!zR$3|O2S4AfRO2S4B!ve:!#8t54A!#7W$4CO5Q4C!w$3DO4O1fZ!$AW>4DO4fYO3O2fH!$F7?L!sr$[O3S4E!vC=MO4!sJ%F!$H?BX!sv$]O3S4G!sv=XO4f\O3S4H!w;oO!#;@,:O2O2S4IfVO2S4J!wBNI!#<p66!#<pC7O3fOO5O5S4KO5S4LO5Q4L!x%3M!v=$^!x%@MO4f]!x%$S!w1@!$GN$_O3S4N!w1=[O4!sJ%O!vdJR!vd-=!vd%PfYO2S4Q!#B;%!wyGf0!w9M!tcFT!tc-?!#OV$!wk5;!wkD<O3fT!wk%RO5S4SO5S4TQ4S!wn3U!vz$c!wn@UO4fb!$R9&!$YM@S!su$bO3S4V!wq=SO4faO3S4W!$OK'c!sw:TO4O1S4Xf7!$O~3b!t%7TO4S4Y!$Yu+O4S4Z!x7C!x/oS!x/->!yl%[!x27:!x2D;O3fS!x2%\O5S4]O5S4^!w#'!wv>^!v}%O2eQ!urE4]!sxF]!sx+!%S%6pB!$SY;10!$SYF!sL-!t}D!${H$Y!t}@;!#;1$!$S;%!#;x$O3eO!$ee$5fZfYf0O3S4_!$]#AQ!#I/&S4`!#@$%\f[!#@$/a!#<s,Rf[!$[7+S!#:W$!sC+Tf\!sC,Uf[!$[r2]!sD,3!s3%!#9w@P!#5l&!|v=PO4f^O3S4b!$\^/`!sZ,Wf_!tV$N!t9@R!t9$aO3Q4W!teC^!#3WCf^!#3V$S4c!$\z/d!sZ,^fc!te$Y!t9@`!t9$e!t9?aO4feO3S4d!$\w/gO3S4e!s6'JffO3S4f!#3`'h!$\w8g!$\w54eQ4f!$f%&V!s+$!$\k~!$\k,S4g!$\nY4`O3O3S4h!#AI&!v^<Q4hO4fZ!|Y+[fZQ4h!$\nU4`O7Q4aO3ei2[3Ha!%/t$[!s+$!$\i+!#NtL4<Q4=O9Q3yO3eQ3l!#X\~!#X\~!#X\?3!#8qC4O3fL!#8q$!#wp-7O2S4jO2Q4iO5S4kO4O3!#f\$!#;/74kO5Q4k!#>Y2l!#du'!#X\kUf8O3S4m!%//0S4n!#X\'!#esA4l!#W3-S4o!#W6~!#W6L4l!#W6%4!#ew{4lQ2;Q3wO8Q4n!#VI2S4p!#VLR4l!#VL-3xO2S4q!#e5Q4lQ2iQ4!#e7h4l!#<\'!#V@2S4r!#V2?4a!#Uu043Q41!#>#%O2S4sQ4:Q3DfZfY!#^R'!#:fBK!#Q2&S4t!#8w&W!#Sk$u!#O2nL!wM$4jO2S4vfSO2S4w!#O'Mv!~B&xO5Q4x!}y3y!#80Ey!#80&fI!v/@!#O8$\O3S4z!#<_<N!#RO&{!w#CY!#P0&S4|!sv=Y!#P2$S4}!w;oP!#6',;!#Hs$~fWO2S5!#O4M4~!#7[67!#7[C8O3fPO5O5S51O5S52O5Q52!x%253!#CeCQ53!#Cf$O2fT!w1@[!sr$`O3S5!%+#=\O4!sJ%5Q20Q4[fZO2S56!#Rj~!#Rj@U!wl-@!wl$57!w97<!w9D=O3fU!w9%8O5S59O5Q59!w93:!vE$d!w9@:O4!#Er%!#Rj,4X!#Fo,4YfbO3S5;!#Df'd!w]:UO4O1S5<!#R:5c!wg7UO4!#R7/5=!#MDCT!#H\C!sJ$!#U5$eQ!sxFS!sxFS!sx+!#P=~!#P=F3~!#7m&!t}=3~!#ay&e!#w0&3~!#P=-[fZf0O3S5>!#P=C!#@h%S5!$k0$5f]f\!#P=-5@!#P=/!#Ox,S!#7M$!#P=,!#Ow,Uf\!#P=2!#_A+33!s3%!#6m@Q!~b'!v#<fQ!#_$$!#P:/a!sW,Wf`!tS$OQ4VQ5;!t?C_!|\Df_!|[%!#Ol/!#O5,^fd!t?$Z!t6@a!t6$fO3S5A!t9=bO4ffO!%,e0hO3S5B!s6'JfgO3S5C!}:+i!#Ol8h!#Ol55BQ5C!#Ol~!#Ol<5D!#OlY5?O3O3S5E!#=n&!v[<Q5E!#j5$!|0&\f[Q5E!#OlU5?O7Q5@O3e!#Oe744Q4:O3eQ!#z0%!#O63!#J7=!#N\~!#N\84!#9lC5O3fM!#9l$F!#:i,8O2O2Q5FO5S5GO4O3fT!#NY;5GO5Q5G!#:H2H!#}%~!#}%X5H!#Lq&m!#Lq%S5IO7S5J!#Lwq5H!#|{D@!#|{<5KO8S5L!#R2lVf9O3S5MO4f=!#R2,5NO9S5O!#z|2!#NcP5H!#~14<!#~1&5P!#~1QY!vZ$iQ4mfTf<O<S5Q!yRb5H!#;9,RO7S5S!#Ng?5@O3f0Q4o!~>9!{-~!{-L!#3O~!#3O85!#3OC6O3fN!#3O$!#r~-9O2S5UO2Q5TO5S5VO4O3fU!#3R<VO5Q5V!#3R2W!}n&5M!#Waz5W!}hEA!}h>X!#\qn!&QH$5YO4f>!}e,!$0j49Q15f^f]!#CD/Z!%sj,5IQ!#CT$4zQ!#~mC!#QTON!xR$5UO2S5[f!s,$\!#MoL5[!x~&]O5Q5]!x]3!#kf$]!#>,?^!#Ts$O2fK!#BY?O!#Tq'5_Q!#m{$54Q4O!v'I4Q!#SrMP!|H79!|HD:O3fR!|H%`O5S5aO5Q5a!v23b!u>$a!v2@b!#R|$O2fV!v2@!#vM'S5cQ4cQ20Q57f\O2S5d!#SQ~!#SQ@W!#3=,B!$#=:>!vmD?O3fW!vm%eO5S5fO5Q5f!vm3g!#H`&!vm>g!#qO$!$#:FV!su$!#rE?VO4fdO3S5h!#Hu'f!st:W!st$!#Sx4e!s~7W!#Sx2i!x'C!w{oV!w{-A!w{;=!w{D>O3fV!w{%jO5S5kO5S5l!vsDQ5l!vt%O2eQ!uoE5k!sxFk!sx+!#Uo~!zD%m!#M-ZI!#M-$n!#M-En!#M-4n!#M--5J!#L]$!#hi+5LQ5N!sS&O2S5oQ5@Q3D!sb%HQ2;Q5KQ!u2E5H!tlFH!tl5HO3eS5p!#X%']f\!#X%$q!#X%B!#;x&S5r!#;c%_f^!#;c/s!#Wd,R!#WF-S!$$]03T!#c],3U!#cH%!#X%,!#WK+33!s3%PQ4V!$#b0T!#\q-W!$3e%Q!s7&5<fdO3Q5hQ2PQ5AQ4d!s`-\fg!s`,^ff!s`$\!w4?fc!w3$h!#40>dO4!sG%!#V^,jO3S5!#mS'JfiO3S5u!#3x'k!#V^8j!#V^6tQ5u!#V^~!#V^=v!|V[r!|V%w!#>c&!v[<Q5w!$=`&e!#BT&5w!#V^VrO7Q5s!#V^:5O!}D%!&`5;9Q4p!$$4$Q4q!#Ki8!#N,MZQ5WQ2iQ5MfUf=!#uvc5WQ!#Ps+!#Mn2ZO3f0fX!#OG/Q!~F%!uq%Q!#47%!#F:%RQ5@Q!#5y\R!xI%x!#43Ex!#434x!#5y/S!w[Er!w[%!sI?9!#\%$!sI>!#T%$!$v^s4;!$%]'4=!$$U+!$vT@4;!#Z_~!#Z_X4;!#Oo%3r!$$R{;Q2;Q3n!vJ&!#Xj`4;!$$O/!$ueT4;Q2iQ3r!$ugg4;!vV$!$uh3!$fPA!$4/$!ztEz!$4;~!$4;~!$4;'!%+w:I!#Ep$y!#Fj,4!#dO$yO5S5zO4O3fP!#W{<zO5Q5z!#KI2{!$e`n!xG,!#`j&|!$eT-8!$eT$5}!#Y,r{!#3`'!t?4;O2S5~!#3j?5{!#gK~!#gKY{O!$eN-Qf4O3S6!$5J{5{!#\gD<!#\g<61!wA&!#fCa{!#fC48!#fC&62!#4fQU!uL$iQ60fPf8!#?<d{Q60!&wF&!#4fL!#^l7YfX!#J/-63O3eQ!$sp~!$spU!%&%46!$ay$64O!$rR@64O5S65Q64!#3s166!#3smfT!$rH16!%U[+!$r>s66!$r>'68Q67O9S6!t;+!$r4@66!#3d~!#3dX66!#3d$fS!#3Wz66Q2;Q47O!vL%!~va66!~v/!$q7U66g01]:S6:fS!$q;g66fS!$q:G6;!~m@!$p}~Q3sO!$p}AsO5Q3s!}\3<!$p}'6=!}_gS!$p|16>Q!$ps/!t?'Q2PQ4?Q!$pEJ4BQ!#3k7?O4!$47B6?!$o2,4E!#nT%4GQ!$mTJ!$lm<!#654:Q4KO5S6@O5Q6@!t|3A!#UKD6A!$l,,4NQ4OQ!$jWi!t{5?Q4RO5S6BO5S6CQ6B!t~3!$s0$!$:4?6D!$i=,!$g:[!tj5>Q4\O5S6EO5S6F!#mT&!tV>F!$euN6E!sxFE!$eu~!$euO6<!t}$!$eu?6<!$eu36<!$<^'!$ejC!#<P&S6GQ4aQ!$^D[6GO3O3S6!#e`$!$M:?6H!$^D36H!#]vU6G!$^D&!#]v7!#;2L6=Q6>!$^=~!$^=^!|157!$Q[$6IO!$\w@6IO5S6JQ6I!~>3K!$\zmfU!$\m16L!$\mJ6K!$\m/6M!#Ao~!#AoMK!#Ao%T!#Ao{K!$\l'6L!$\l36N!#ArSKO!$\l26O!$\lQ6KQ6:fT!$\kg6K!#I/+!uS3P!#Ab@!$\j168Q67Q!$\a/!#Hu&Q2PQ4tQ!$\-J4wQ!{r8Q!#4_EQ!$Zs,4zQ!$Z+$4|Q!$Y=J5!#=3M;Q51O5S6RO5Q6R!t|3!$P>$!$Wn?6S!$Wn,54Q55Q!$Vui!t{5@Q58O5S6TO5Q6T!t{3!%%D$!$UX?6U!$UX,!$S6D6C!#@$EC!$T0N6B!sxFB!$T0~!$T0O66!#FwE6!$T0366!#>P'!$S}C!#7w&S6VQ5@Q!$M$[6V!#>P$W!#o}D6W!#o}36W!#>PVV!$M$?69!$M$~!$M$&!|458!$Ke$6X!$KeA6XO5Q6X!|U3Y!#VZ~!#VZYY!#;i%U!$Kd&6ZO7S6[!#;orY!$+2$O8S6\!#@;fV!$Jv16]O9S6^!#9|1!#<mRY!#<m-!$JgU6YQ6:fU!$Jf%6_!#<mbY!}z,`O7S6a!#<b?!$Je%6M!{{9!z-~!z-L!}4_9!$CG$6b!$IGA6bO5S6cQ6b!}73d!{S&V!#D>{d!{M$!$HhhfW!$H[A!$HF/6Z!$HFT5\Q!vF8eO4!$G3B6e!$G3,!$Fep!xh5=Q5`O5S6fO5Q6!$B626!$B6$!$E}?6g!$E},!$EW$!$EMi!t{5BQ5eO5S6hO5Q6h!t{3i!t{$!$D3?6i!$D3,!$B9[!tg5AQ5jO5S6!s'$!$?}E6k!$@wN6j!sxFj!$@w~!$@w06l!#@}ZZ!#@}$m!#@}Em!#@}4m!#@}-6[!$@w26\Q6]Q!$@n/!#;b&Q!u%E6Y!tcFY!tc5YO3eS6n!#Dg%!$@cB!#4#&S6oQ5sQ!$;1[6o!vh%p!u'$!#dd@p!$;136p!#DgVo!$;1?6^!$6TC6N!$;1%6O!#<58!$;1O6dQ6:fV!$;0g6d!#A++!#8X7fX!#?g-Q!x^%!uK%_!$;-/6`Q5@Q!|0]!%@w$6q!zKFq!zK5q!|00a!wXEP!$;-C6;!$;-~!$;->6<!#_i'6>!$;-J6<!#J$~!#J$Y<!#AS%R!#AS{<!$;,'6>!#y\c<!$;,a6<Q6:fR!$;+g6<fR!$;'~!$;'~!$;'>!#?&44!$9v$6r!$9vA6rO5Q6r!#A42s!$,%nR!$9u16t!}6+!$9ks6!'}l+!t5/!$9a@6!'}l~!'}lY6!'}l&Q!~E|sQ2;Q61!vI&!~Eb!'}l/!$8dU6sQ6:fQ!$8cg6sfQ!$8bc63!~S4!~M'!&<T8R!tT25zQ60!&:k36rfQ!&:Q?:!&-l':!&:Q~!&:Q$R!&:Q86u!&:Qa!$8P/v!$8P}u!~M,!t5-!$8JAu!~M~!~M[uO!&:@~!vI&!$8J&v!~Mdu!$8JbufTf0!$8Dhuf0!$8D5!&9Pd!~`$i2\2z!%`=$\i2]2i!#R6$]!#R0$i2^1ii2_1z!sh&C01!sh%^12_i2`1l!sU$`!s+$C!#Re,!sQ-C12`i2a2z!t%%a!sRB_i2b1o!sK$b!sQB!sF%X!#Ms13_!'-_$!s=$^f0O!uu'501030111!'/~%^pB212H!s]&2}!'@g$!#A?D=!zyO!'hx=3O!'hxM3!'UQR3!yE2!'hrg<!$<D0O!'hrA!'la$!'Cx~!'Cx-4O!'Cx12u!'h^~8fF!}a2!$Z+~SQ1sf=O5O5S6w!#4L$vO2Q6w!$T]'E!&o7L6wO5fE!&}T~!&}T:F!#=$9x!&}T~!&}T'6x!&}TU6x!#<>~!#<>Yx!#<>~!vI'!'3Xk6x!$YZ/!&|vRKQ6xfHf0fF!&|ve6x!'h^~!'h^~!'h^?31!#:ZF2t!#8Qa2f:O!+0272!+E>@l!xm&!#<%i2!#<%N2!#<%R2!#<%v;!#U}0!#<%B!vP%!#<%~!#<%-3!#<%23<!#<%~8fE!#<%~!#<%6<!#<%$y!#<%,y!#<%'D!#<%MyO5fD!#<%~!#<%:E!#<%9z!#<%~!#<%+z!#<%Vz!#<%~!#<%Yz!#<%~!vI'!#<%lz!#<%_JQ6zfGf0fE!#<%fzf!+[V~!+[V~!+[VK!uu$!+:v$!&t=-!#P\$S!s+$_i2c2g!#R+$c!#QS8512_f0O1!s\-!$U_Q!,J+$NQ2JO9Q2NO3e!sd'!xlMQ2bf7O1!,L=/!sq$!t_$!#:#$!,L7;i2d2I!+sU$d!s+$6f0O!sB%6!s+$Fi2e1c!s1$eo").
Qed.

Ltac pg_known c d ::= first [ eapply pg_err_kc | eapply pg_loadl_kc | eapply pg_avail_kc | eapply pg_look_kc |
  eapply pg_decl_kc | match goal with IH : forall _ : G, _ |- _ => eapply IH end ]; pg_leaf.

Lemma pg_dec_kc : forall c d g user, pg_kc c d g ->
  pg_mall (gz_decomp gops gfuel g user) (fun r : G * list Z * Z => pg_kc c d (fst (fst r))).
Proof using gret_mret gbind_mbind gunr_munr.
  ltac2:(KReplay.run1z (kr_t_UPGets ()) [] "##v-p%1p%2p'2g0000S10Q10g001Np,3ptrp,2DSp,2ISO3S11g00E:S12g003<S13f3f2f1O3g00;7g005dS14Q14Q!sQ$2\S15Q10O1O2S16Q10O2S17Q17g023Yg007XS18p,2StO1!t?3p,4gopsp,5gfuel!s-'f2f1g00d6S19!t&$g027ZS1:!s`,g01:AS1;!sx3f2O4O3S1<g015HS1=O<S1>Q17!u$$6Q10Q!t\&Q17O2S1?f0!uC%Q!u>&Q1?f1Q12Q1?g00OZS1@f2g02DSS1AO2S1Bg00CoS1CQ!uNC!u|$0HFS1D!tJ'D!t8-g01c`S1E!sd3g02B1S1Fg01bPS1G!sF50K8S1H!ts$1f6g01l3S1I!sN6A5S1JQ!vW/Q!vR67O4O3!sLD1!vx%KO2S1Lf1O5S1Mg01o`S!y`5Q1Jg02EgS1O!s{@Q1M!tJ%LO2Q1MO5i204usern0112000020001S1PO5O5f0O4Q1HO4O7Q!wEIQ!w@9Q1P!sr%2!sA$@f2Q1=O2Q1Hg00UXS1Qg00JSS1RO1n0100!tX'0S1SO4O7!s;-101i211pi222g1i233accn2001121000121122123i242x0i252r!sF'4!sF'1125i261xpB0126S1T!u3$3f5f4g008bS1U!u60U!uM%f0O3O3S1VO3S1Wi271r!sh$7S1XQ1Xg02G5f4f3!|h/Q!|c&Q1<Q1=g00YES1Yg00Y`S1Z!~z%Z:S1[g00[GS1\!|r81f!x|$]Q!sY'\RS1^!sQ7f!tp$_Q1Y!sR%Q1[Q!s{63O4O1S1`f5O3!sO'^!sL7S1af4O3O2f0!sw@4!tt$6!st?5O4f6O3g00^<S1b!su@6!su$8O3S1c!sx=6O4S1df7O3S1eQ!#6i&^Wg00_7S1fg00_cg00`O!s@%a8!s-&a!sS$QQ1RO1O2g00bBS1g!sC%bkg00:XS1hO1O2O3Q!s?$Q1hO2!u3$cJO2!xD$fO1O3!y;$fO1g00dV!sg%e4Q10f2O!#6V$eR!#7W$4g00f0!#49%0fNg00g2S1i!s8'g]S1jg00h<S1kQ1kg00h\S1lg00i<Q!sN&Q1jQ!sD$Q!s?%`!t@%jKS1m!ts$R!uD$jnQ!s6$g00kU!u[&!tO$l:O7S1ng00lZQ1kO1Q1nO8g00m!t1-l!sj$m^f0f2g00nPQ1!s-$jS1oO2!wT$2g00oJf!u\$Q1oO3dg010!~Y%Hf1O3O4i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!|_$;i2<4__x2!s4$<S1p!xK%!xx%f0f1!y~'f1f2O3pB1000pB112;!s+$<S1qf0f9!yt:7!yt$2O3i2=7__arith!tU$=Q1pQ!sa$8!z-77O4f1O3!sQ%O4!|s$cQ1eO2ei2>2H0!t~$>i2?1H!s1$?f1f0O2n20!#4q&!#4U$000!sc$]Q1_O2eQ13f4f3f2O3eO9Q17Q1W!#<1,3f7f6Q1V!z=$4OS1r!#<Q0?f1!#<D;Q1B!#7db!#;y3Q1FQ!#;o4Q!#;j'9Q!#;e4Q!#;`E:!#:<$KO2S1s!#;:$tQ!#;57Q!#;0Ct!sr%sO2Q1tO5!#;$2u!#;$qu!sr%!#:M5!#:;6!#:/6!#9y%9f8!xX$!#9O$O3i2@2Ha!{;$@f1!y$,:f9Q!#:D8!tr+!z:$4O3O3O3!y633f<f;!sgD0!#Cg$!sg%!z3+!y}9@f5Q1AO2!z+~!z+9<!z+Z=!z+-v!z+%w!z+[w!sr%vO2Q1w!z+5x!z+rx!#B-05!#B-&!#:q&!#A|0!zRI!z>&>f=!z>0!z8&2!yT2?f>!yTC!u'1!zK%f5!yf,@f6!yG$S1y!uA$2!yy'2Q!#JF$!y^~!y^7?!y^Z@!#IFG4O4S1zO3O2S1{f4O5S1|!z+[|!t@%{O2Q1|!z+5}!z+$3!z+l}!sr%!z+'8!z+S!yp&CfB!yp0f0g00WlS1~!x5p>!x5Z?!x5H3!z~$2S20f3O5S21!x2Z21!t=$20O2Q21!x2422!x2$2!x2&S!}U+BfA!vc-S24!#I_,`fA!#HM+af@O3!#I|A!{_,!zIIz!z4>25O4O1fBO!#Iw<Q25O4fAO3O2f1!#It?!sr%C!sr,d!s3%!#LB@C!s\$E!tP>fCO4fD!v6KC!y`ZD!y`H8O4S26!yc%7f8O5S28!wLG26O3Q27O2Q28!wL59!uz$F!wL@9O4fE!wL$A!vn@E!sr$G!vn?FO4!sG%2!vqI0!vqZH!vqH<O4S2:!vq%;f<O5S2<!vqH:O3Q2;O2Q2<!vq5=!u}$J!vq@=O4fI!vq$FQ!#R8A;!su$I!vt?;O4fHO3!#KR'J!sq:<!#Sz&!#L&1I!s{7<O4f5!#L&+S2>!wyD!wqXG!wqH;O4S2?!wq%@f;O5S2A!v7DQ2A!v8%O2eQ!u6F!xhF?O3Q2@O2Q2AO5S2B!tRFB!tR+i2A1b!yE$A01!#]3&B2H!#Qm$Bi2C2H!#R/$C!#On11!#On+!#PA$!#P<7!sL-S2C!ueD!#Bm823O3O3S2D!uQ$A!uQ@DO4f@!v}%13fAf@Q2DO3eO4!#By&!#?/H23O7Q24O3eQ!#=s?22!#;$$!#?@&7!#?@BS2EQ24Q!v&]E!v&%F!v&FF!v&5F!v&WE!v&'!y?1!}>$A!#Fq-Q1y!#Fr~!#Fr7=!~CZ>!~C%<O2S2Gf2O5S2H!#A@Z!#8&$2GO2Q2H!#6}4IO5O5f1!#FLj2I!sr%!z2'6!#FLYAf@!#FL/e!s/$@i2D1l!s1$Di2E2g!~=%E!~7%i2F1g!#N:'!~<$12F12Df0O1!sf'G1z!s1$G!s+$1!~q-!s[-112G!s[/H1a!s1$HO8!yi%g00=0!vFI7Q1>Q1TO9Q1X!}i$!sf%2HMQ!#sQJf2f1O8!sf%i2I2Hg!t\$I!s+$!uy%Fi2J1d!s1$Ji2K1c!s1$Ko").
Qed.

Ltac pg_known c d ::= first [ eapply pg_err_kc | eapply pg_loadl_kc | eapply pg_avail_kc | eapply pg_look_kc |
  eapply pg_decl_kc | eapply pg_dec_kc | match goal with IH : forall _ : G, _ |- _ => eapply IH end ]; pg_leaf.

Lemma pg_fetchl_kc : forall c d n g, pg_kc c d g ->
  pg_mall (gz_fetch_loop gops gfuel n g) (fun r : G * Z => pg_kc c d (fst r)).
Proof using gret_mret gbind_mbind gunr_munr.
  ltac2:(KReplay.run1z (kr_t_UPGets ()) [] "#%8Bp%1p%2p%3p%4p'2g0000S10Q10g000NS11g000mQ!s-$1Np,3ptrp,2DSp,2ISO3S12g003<S13f4f3f0O3g004OS14g005dS15Q12Q10O2S16g02I^S17g007XS18p,2StO1!s}3p,4gopsp,5gfuelf2f1O8Q16Q13f6f5g008bS19!t#%f0O3S1:O3i201rpB0120O3pB1000i211gpB1121S1;i221n!sG$2!sa$3f3f2!u$&9?!t-$!t1$5f4Q1:O3!sr%S1<O2Q14!sC$7Q!u'Kg00:XS1=!u1%<O3ei232Hg!s{$!t%%1Q11Q1;!tZ&5f4!tZ&;7S1>Q15Q16g00E:S1?O2S1@!tP$?!tP'Q1@O2S1Ag00OZS1Bg02K3S1C!tf3f1O4S1Dg02B1S1EO2S1Fg00=0S1G!uDD!tA$@g022JS1H!usLf1O7!sa$!xk&Q1Af0!u2$AQ1Bf0g00UXS1Ig00JSS1JO1O2g00CoS1K!tbF@g00HFS1L!v0'L!xy&1Q1IQ!su$4g00njS1MO4S1NO7S1O!tN'FQ!t3IQ!t-6g00K8S1PO4S1QQ1MO4O7!suUQg01]:S1RO4O7S1Sn010!s#$20000!s401S1Ti242x0i252gai262ran2001124000121125126i271x!yn$7S1UO9S1V!w8+Q1Dg01jgS1WO2S1XQ!xiH5!x-%g002\S1YQ10O1O2S1Z!~,&[!wP%6DS1\!{~OP7S1]!sM3Q1Pf1O5g01LTS1^g01ATS1_!{47g00J5g00kUS1`!x]%1S1aO2S1bg00d6S1c!t{%9Q1[!u;$Z!zC,!zQ%!uD%Q1Af1!zV,2!yU+2S1d!y=\g01o`S1e!uY6g01l3S1f!sA3g00ARS1g!#4~$2g01mCS1h!sM51<^S1ig01=jS1j!sF%g01nSS1k!vJ7O2Q1Pf0O3f1O5O5O5S1l!|3,!{$&S1m!uc\Q1lQ1P!sq-n!z~-101i281pi293got!zu&8!zu-9S1o!{438126!{/'pO9!{+2doS1qO2!{%I!za%2HMS1r!zaN2L@S1s!x-828hS1t!sA5b!w#%Q1RO8!z4OdQ1OQ!~a3i2:2gbi2;1l!vR3:12;S1ui2<2rb!vX6<!vX'vO9!vBI2!}}%QHS1w!sUDf1g02<YS1xg00Sf!uI'g02MPO2S1yO8!sx$!#6`Z0!z[4i2=2g'!uL$=S1zO9!yv1S1{!s71!sE3|!t7$5!#<'26O2S1}!wa,0Q1}!w\&}f!u7J6!#8h,f0O4S1~O7S2!#;0$}g00MOS21Q1Bg02NiS22g00[GS23!}`7S24O1Q1P!~\$3^S25!s_$17gS26!sW7!sR&0O<S27!sR%94S28!#35/:AS29!~w83!sf$O1O2O2S2:!#@jNf8!#@d$!vBJQO7S2;!{H3>4donen0112>!#;3&i2?2g1i2@2r1!{_3?12@!{V6>!{V&2<!xV$3f7f6Q!#DJ&!s/$6Q1?f0O3O3S2=O3S!sY&0S2!#Cz$!sY&!#Cw+2@Q1F!x2$?Q14!s}$?!}}&!#AhJQ!#AcN3O7Q1U!#5?/!#CL43O4S2AQ1W!#5QNQ!#=/MQ!#=&83O5S2BQ1^Q!#<{53O4Q1aO2S2CQ!#<b'S2DQ1pO9S2E!uH,2AQ1qO2S2F!u4O!#7ZLQ!#7U7Q!#7P52Cf3!#7P,!#5}OQ!#5xF3Q1xQ!#5_$!#4\42G!#4\>!{%&9f8Q!zi%H!zQ'IO3f0Q1>!yuV2O7S2JQ1U!{T&8f7!{T$S2K!t+%!tD&8f7!tD$!tA'Lg02P7f7f6f2g00YES2Mg00Y`S2N!#P/$Z:S2OQ!#4}52O4S2PO1S2Qf7O3S2RQ!sZ'\RS2S!sW9Tf6O3S2UQ2M!sU%Q!t+9!{q$VO1S2Wf8O3S2X!sU'S!sR9Y!tS%ZO2f1!t$@4O4O1S2[f9O3S2\!s}=5O4S2]!sM%^g00^<S2_!t%@6!t%%`f;O3S2a!t%=6O4S2bf!wg$cQ!#T:&^Wg00_7S2dg00_cg00`O!s@%a8!s-&a!sS$!#F?&g00bBS2e!sC%bkS2fQ1=O1O2O3Q!s=$Q1=O2O3g00cJO2Q1cQ2dO1O3Q1Y!s0$g00dV!se%e4Q10f2O2f1g00eR!~H%4g00f0!#>>%0fNg00g2S2g!s8'g]S2hg00h<S2iQ2ig00h\S2jg00i<Q!sN&Q2hQ!sD$Q!s?%`!t@%jKS2k!ts$J!uB$jnQ!s6&!#Ih%2!tM$l:O7S2lg00lZQ2iO1Q2lO8g00m!t/-j!sh$m^f0!{/$nPQ1?Q1MO2!wK$?g00oJf!uU$Q1MO3dg0106!t:$Pf1O3O4i2A4__ffpB212Ai2B8__varmap!s8$Bi2C5__wit!s5$Ci2D4__x1!|W$Di2E4__x2!s4$ES2m!xB%!xo%f0f1O3!s2&1f2!#W_&pB112D!s+$ES2nf0f<!yn:7!yn%of2O3i2F7__arith!tX$FQ2mQ!sd$;!z$77O4S2pf1O3!sT%O4!}0$aQ2cO2ei2G2H0!u+$Gi2H1!#49$Hf1f0O2n20!#4g&12!s/&!sc$RQ2UO2e!#<D%f2O3eO4Q16Q2K!#BH,3f:f9Q1:O3!#<O&!#V#,1Q1T!#R?6!#4U%<f;!#4U/qO3i2I2Ha!vL$If1!t3,=f<!#>I,~O3O3Q1B!#U|,2S2r!#>#8!#F>Z4!#Ms42s!#=o?4O4S2tQ1EO2!tE`PO4S2u!tC$S2vO7S2w!svT2uQ1RO4S2xO7S2y!#W>>!wT&Af@!wT0zO3f0g00WlS2{!tz93!vA2S2!#Hq$3f@f?!ss0}!#8X,Wf?!|7'Q2Yf>O3!sC-[f@O3S2~!#6T<4O4S30f?O3S31!#8VC5!|c$32fAO3S3!tE+bfA!tE0!sb8>O4O1fC!t{,S!sI7fB!spE8!tT%4fD!ss?8O4S35fCO3O2f=!sw@@!ti$E!st?AO4fEO3S36Q!#:oA;!tl%7fGO3S38!sy=;O4S39fFO3S3:!#4@'H!s}:<!s}%;f6!#4E&!sY+G!t+7<O4S3<f5!#4s038Q3:O2ei2J2H!#6y$Ji2K2H!#7;$K!#4t<!#5G$!#5BG!v;=!#KG4Q2|O3O3S3=!uV%>!{5/!uL4Q3=O4S3?f>O3!#6L%?f>Q3=!#6M%!#4Z$!~;I2|O7S3@Q2}O3e!#HY&EO2S3A!#5Qp5!#42$3B!#dFZ3BQ!#dA$!#3~0!~{&BfA!~{/3CO3f0Q!#3k$2vQ2z!wZ$~Q31!xo$!v{+]f@!|%$2!s7'`!}2%!s3%p!}?G?!|F$!}<@?O4!~R%!spA9!xl%D!};A9O4S3EfD!u-$>!sw@A!ti$!|j$F!sw=BO4!sJ%G!~4,3;fHO3S3H!s6'<!~$%I!|~+I!tB:!{%$!}V6H!tI7!{/$J!}V4HQ3IO2e!}P%!}JiS3K!}MVv!}M%L!uJ$@!}J@LO4f?!}G+@f?Q3L!}G/2wQ2zO3e!zS'xQ2zQ!tcXx!tc%M!tcFM!tc5M!tc0y!tc%i2L1bn0112L01!#P|$!wW$L!~]/Q3A!~^]3!~^&N!~^\N!#?d$3OO7S3P!~d22}O3e!u7D2r!u7]2!#CB43QQ!#CB>2O4S3R!#CBa2!vV&S!vV\S!#66%S3T!#C9E?f>!#6G,O3!};%Ii2M1z!s1$Mi2N2g!}+%N!|~-12801!#H^$112Mf0O1!sa'O1a!s1$OO8!wU'!#^iK2J!#^<$2L!#:?%3RQ1WO2S3U!#:?8!#^<~!#^<14O5!#^994!#^9&3V!#^9+Q!#nn02tQ!#niP!#^0x3Vf4O5O5S3WQ1RO8S3XQ1vO9S3Y!#^9q4!#^9&S3ZQ1zO9S3[!#^-E:f9!#=q/\!#^''!v3$2DQ1p!s2$!#^Y$!#6/%!#p[&9!#pw$!#fa%3]O3S3^!sq%Q2Ig01Fmf8f7!vV+2BQ!#c5+Q2MQ2XQ2Z!s/$!#[8&30f8O3S3_O2S3`!#>y'32f:O3S3aQ2c!#GE,of<O3S3b!#?:+;O3S3c!#;_'=Q34!#U2$!#;v/<Q35!#T+23bQ3c!#;_&!#E]c2BO4O1f8!#98>2BO4f7!#98'8f7Q2BO3eO7Q1[Q3^!#tx,3f;f:Q3]!#Te/!#u;&1Q!#wp8!xR&=f<!#3|/!#T\+!t&'>f=!xI:Q1L!xR&1f0O4!xV%dO3!#vU2!#;F$!sjC0f2!sj'e!#W#2!#~U75!#V-,3fQ1mQ!#{'2!#zw6Q3C!u\+2!tu2CfB!tuC!#8n&!sF%!uo%f5!u/'g!#Wp$6!th/hQ!#IEnQ!$$N7Q!$$I4Q!$$D$3O2Q!$$?4Q1iQ!$$5&Q!$$054!$$0&3O3!#4S$O5S3i!#<w3!u=]3i!$$,-!#4,7GfF!#4,/j!#Jx,!v6d2!v6X3!v6'2O3!#nm$O5S3k!#Y023l!u9&FfE!u90m!~x-W!#K3-Y!#L5$!#Y0,F!sC+30fEO3!#Xk,32fG!sa,b!s3%!#LO@DO4O1fIO3S3n!#3z;fDO4!#KC$o!sv,34fJ!tY,5fI!tY$C!t<@F!t<$K!#Mb>GO4!sG%!#Lf'7fMO3S3p!s6'9fLO3S3q!#7>'NQ!#V}7MQ!#Vf5pQ3q!#L6sr!#JQT3l!~w%s!#[%CQ3sO4!#Pj$eQ13fEfDQ3s!#VWU3lO7Q3m!#L_+!}36k!}3,S3tQ3mQ!uSXt!uS%u!uSFu!uS5u!uSWt!uS'!#MJDh!#6c~!#6c/1!#3SW2!#3S&1O3f2!#3S&v!#6cnv!#6cCEfD!#K<6!s+$;!s+$!#K1<;!#K1+!s+$M!s+$8!sV98!#Ka/!s+$!#K\+2EQ2I!zp$!$'g]!#Hx|!#K185!#K1%f5!$$F~f5!$$F=!x3&;f:!x30!#Ht-3XQ1v!#Ht%:f9Q!#HW$w!sQ%Q3\g02QOf9f8Q3WQ1R!#H>%3_Q2MQ3aQ2^O2f3Q2aQ3!#H&,34f=O3S3x!#8f+<O3S3y!#7<'>Q3D!#H&5=Q3E!#H&3xQ3y!#H&KS3z!#4XB3WO4O1f9!#4??WO4f8!#4?'!uv%O3eO5Q1[Q3w!#H,/<f;!#H,=u!#H,5!$4d&>f=!#H,A?f>Q!#G[8Af@Q!#G1F3f!$?R6!#Fz2:12;!tc&CfB!tc7!#G42DfCQ3gO3Q!#FA92sQ!#t:2!t/&HfG!zN3!#_b%|Q3j!#A:/F!#A:-E!#A:1G!#A:-F!#A:2H!#A:-H!#A:DE!y+$J!#?|>EO4!#A[${!#A7/K!#A7-J!tV$D!t9@G!t9$L!t9?HO4!sG%!#A7,NO3S3|!s6'9!#AG$}!|K+O!#A78N!#A76|Q3}!#A7s~!v4->!#Ex-?!#Ex$e!#Fr&!#ox03@Q3j!#?v+3OQ3jQ!ss/!#?WKOO3O3S40!#j|&!v}<Q40!#v0$!tc-40!tc0P!tc%!#?-F3QQ!#`Q2!#?k$!#:k,!#;s~!#;s03YQ3\O3eQ1>!#9=%3ZQ1z!#4u%O2Q3\g011:f9f8!#[A&Q3zQ3`!#5A&f4O3eO6!sd$3f:f9f0O3!#D\&NQ2q!wa14O1f;!{2?1O4f:!}70Qf<!sW,Tf;!|B$!$0'%Q2Wf=!~8/=!}rE:O4O1S41!#wE?f:O4S42!$#k1`!#kp-b!#k[$f9!tL';!#~z$!s3%J!s3%!}H+DfCO3S4!sF+EfBO3S44!}1+DQ4!#q$6CQ42!}H343Q44!}Hr!|PU1N!|P%5O!xCCQ45!xD%!|P&;f:Q45!#I%/OQ2q!{k1!zc-[!zc%!|m>2G!#C{$!}8EU!#h'~!#h'32!#h';2!#h'&46!#h';3R!#h'~!#h'K46!#Jq$!#Em{2!#Em=!#E{12L!xTB|Q2?O3e!y'$>!$U'+2H!sG$6!$U=,}f1!$U09!$TM&Q!$RRQ;f1O8Q!$Q~2!$Qv0!#B&2!$Qj:!tt$!|9%!$Q-+!#C{-!u;%!#E#$!}S6!#O#%!#d}+!#DE+!#ea2!s]7!#dp'!#Db%6!vI85!vI\>!vIZ!v5&@f?!v572!uV,Af@!uV>Q1~!#e@&O3Q!#Ee%!y,'!#e$I!$Zy,3!vL$7!v%'1Q1BQ22Q2V!$ZM%Q25!s9$!$ZC43O!$ZC$Q27!sH$8!}--!$Z453!$Z41!w:P@f3O8S4!#U[I6Q3NO7S48!wi?!wU&DfC!$Xl-49O3f6Q2{!vC02f1O4S4:!sZ&CfB!sZ0;!#>1/!$16,T!$<A1W!#<8$<!s6'Y!#<8$=O2S4>!#>W+[fDO3S4?!s6']!#dE&3FQ36!sv-o!#d0-p!#J:%@!#;S>fCO4O1fHO3Q3o!#=z+41fJO3S4!sb'42fIO3S4A!#=c'KQ37!#=z5JQ39!#=z3@Q4A!#=z~!#=z>4:O3S4!#s`$B!#=o?BO4fA!#=o'BfAQ4B!#=o+6!z%K4:O7S4CQ4;O3e!|O-P!|OD2!|OQ2!$c]24D!}l$!~`4!|fNAf4!$cqL2u!$:[4!{v$EfD!#5%/f0f?f!zo$4<Q4=!s/$!{3'30!$CS%!#Qy,!#db,b!#R\1!{&8!xL%GO3Q3GQ!#QX-!#Rj+35fG!t5$AQ3nQ3{!#Po/KO3S4E!s6'9!{a%!{:,L!#Po8K!#Po54EQ4F!#Por4GQ4>e!#3o%f3O3eO!%'%&47Q49!#PR&6Q3NQ49Q4G!|+L3NO3S4H!v^$!$I;>Q4H!$I<$!|+&CfBQ4H!|+/48!tX%!#@_;!zO&Q4D!zPP?f2!zPM3S!zP3S4I!}@%!tf1!|106Q4CQ4I!#8]1!s\$!#I;,!#QP$!$3$G!s+$L!s+$!#R$<L!#R$96!#EhH!#>}$|Q2<O9Q2@O3e!sdU!#Hk$FQ!%%r+X!#HoLg02Rf!x6M1Q1bO8!#J4%!$ts?!uI6!yFMQ2ff3O1!#Bq$@!x0'!#48$1i2P2I!$Zx$P!s+$2f0O4!s0%i2Q1d!s1$Qi2R1c!s1$Ro").
Qed.

Lemma pg_fetch_kc : forall c d g, pg_kc c d g ->
  pg_mall (gz_fetch gops gfuel g) (fun r : G * Z => pg_kc c d (fst r)).
Proof using gret_mret gbind_mbind gunr_munr.
  intros c d g Hg. unfold gz_fetch. try (eapply pg_fetchl_kc; exact Hg).
  pg_walk c d. all: try (eapply pg_fetchl_kc; pg_leaf).
  all: idtac "GOAL7"; match goal with |- ?G => idtac G end.
Qed.

Lemma pg_skipl : forall C n (g : G), x_pos (g_x g) + g_skip g = C ->
  pg_mall (gz_skip_loop gops gfuel n g) (fun r : G * Z => snd r = 0 \/ x_pos (g_x (fst r)) + g_skip (fst r) = C).
Proof using gret_mret gbind_mbind gunr_munr.
  intros C n. induction n as [|n IH]; intros g Hg; cbn [gz_skip_loop]; [apply pg_mall_unr|].
  apply (pg_mall_bind _ _ (fun r : G * Z * bool =>
           x_pos (g_x (fst (fst r))) + g_skip (fst (fst r)) = C \/ (snd (fst r) = 0 /\ snd r = true))).
  - destruct (negb (x_have (g_x g) =? 0)).
    + apply pg_mall_ret. left. unfold gz_skip_have. cbn. destruct (_ >? _); lia.
    + destruct (negb (g_eof g =? 0) && (s_ain (g_strm g) =? 0)).
      * apply (pg_mall_bind _ _ (fun _ : G => True)); [apply pg_mall_true|]. intros a _.
        apply pg_mall_ret. right. split; reflexivity.
      * apply (pg_mall_bind _ _ (fun r : G * Z => pg_kc (x_pos (g_x g)) (g_skip g) (fst r))).
        { apply pg_fetch_kc. split; reflexivity. }
        intros [ga ra] Ha. unfold pg_kc in Ha. cbn [fst] in Ha.
        destruct ((ra =? -1) && (x_have (g_x ga) =? 0)); apply pg_mall_ret; left; cbn; lia.
  - intros [[g1 r1] stop] H1. cbn [fst snd] in H1.
    destruct stop.
    + apply pg_mall_ret. cbn [fst snd]. destruct H1 as [H1|[H1 _]]; [right; exact H1| left; exact H1].
    + destruct (g_skip g1 =? 0).
      * apply pg_mall_ret. left. reflexivity.
      * apply IH. destruct H1 as [H1|[_ H1]]; [exact H1| discriminate H1].
Qed.

Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

Lemma pg_client_frame : forall c s s' m m' sp X E n, frame c s s' m m' sp X -> client c s sp E n -> client c s' sp E n.
Proof using CLAWS env ptr. exact (proj1 CLAWS). Qed.

Lemma pg_client_keep : forall c s s' m m' sp X E n (x : word), frame c s s' m m' sp X -> client c s sp E n ->
  E <= bv_unsigned x < E + n -> outside X (bv_unsigned x) -> m' x = m x.
Proof using CLAWS env ptr. exact (proj1 (proj2 CLAWS)). Qed.

Lemma pg_client_stack : forall c s m O sp tp lo E n, env c s m O sp tp lo -> client c s sp E n ->
  E + n <= lo \/ bv_unsigned sp <= E.
Proof using CLAWS frame. exact (proj2 (proj2 CLAWS)). Qed.

(* ------------------------------------------------------------------------- *)
(* The model                                                                 *)
(* ------------------------------------------------------------------------- *)

Definition pg_kl (x : G * list Z * bool) : @M St (option G * option (list Z))%type :=
  match x with
  | (g2, got, _) => gret gops (Some g2, match got with [] => None | _ => Some got end)
  end.

Definition pg_ks (len : Z) (r : G * Z) : @M St (option G * option (list Z))%type :=
  match r with
  | (g1, r1) =>
      if r1 =? -1 then gret gops (Some g1, None)
      else if len - 1 =? 0 then gret gops (Some g1, Some [])
      else gbind gops (gzgets_loop gops gfuel gfuel g1 (len - 1) []) pg_kl
  end.

Lemma pg_unfold : forall (g : G) len,
  gzgets gops gfuel (Some g) len =
  if len <? 1 then gret gops (Some g, None)
  else if not_reading g then gret gops (Some g, None)
  else gbind gops (read_unstall gops g) (fun g' => gbind gops (gz_skip_pending gops gfuel g') (pg_ks len)).
Proof using. reflexivity. Qed.

(** gz_skip's and gzgets' step over [k] bytes of out. *)
Definition pg_upd (g : G) (k : Z) : G :=
  set_pos (x_pos (g_x g) + k) (set_xnext (x_next (g_x g) + k) (set_have (x_have (g_x g) - k) g)).

(** One round of the copy loop with bytes in out. *)
Definition pg_body (n : nat) (g : G) (left : Z) (acc : list Z) : @M St (G * list Z * bool)%type :=
  let k := Z.min (x_have (g_x g)) left in
  let window := lsub (b_data (g_out g)) (x_next (g_x g)) k in
  let '(k', eol) :=
    match find (fun p => snd p =? 10) (combine (seq 0 (length window)) window) with
    | Some (i, _) => (Z.of_nat i + 1, true)
    | None => (k, false)
    end in
  let bs := firstn (Z.to_nat k') window in
  let g2 := set_pos (x_pos (g_x g) + k') (set_xnext (x_next (g_x g) + k') (set_have (x_have (g_x g) - k') g)) in
  if negb (left - k' =? 0) && negb eol then gzgets_loop gops gfuel n g2 (left - k') (acc ++ bs)
  else gret gops (g2, acc ++ bs, false).

Lemma pg_loop_have : forall n (g : G) left acc s Q ms, x_have (g_x g) <> 0 ->
  implM usegs (pg_body n g left acc) s Q ms -> implM usegs (gzgets_loop gops gfuel (S n) g left acc) s Q ms.
Proof using gbind_mbind gret_mret.
  intros n g left acc s Q ms Hh H. cbn [gzgets_loop].
  replace (x_have (g_x g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hh).
  apply pg_implM_gbind'. apply pg_implM_gret. apply evt_done. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbn [andb].
  replace (x_have (g_x g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hh).
  exact H.
Qed.

Lemma pg_loop_fetch : forall n (g : G) left acc s Q ms, x_have (g_x g) = 0 ->
  implM usegs (gz_fetch gops gfuel g) s
    (fun r s' ms' => if (snd r =? -1) && (x_have (g_x (fst r)) =? 0) then evt usegs (Q (fst r, acc, true) s') ms'
                     else if x_have (g_x (fst r)) =? 0 then evt usegs (Q (set_past 1 (fst r), acc, false) s') ms'
                     else implM usegs (pg_body n (fst r) left acc) s' Q ms') ms ->
  implM usegs (gzgets_loop gops gfuel (S n) g left acc) s Q ms.
Proof using gbind_mbind gret_mret.
  intros n g left acc s Q ms Hh H. cbn [gzgets_loop]. rewrite Hh.
  replace (0 =? 0) with true by reflexivity.
  apply pg_implM_gbind'. eapply implM_mono; [exact H|]. intros [g1 r1] s' ms' H'. cbn [fst snd] in H'.
  cbv beta iota. revert H'.
  destruct (r1 =? -1) eqn:Er; destruct (x_have (g_x g1) =? 0) eqn:Eh; cbn [andb]; cbv iota; intro H';
    first [apply pg_implM_gret; exact H' | exact H'].
Qed.

Lemma pg_body_found : forall n (g : G) left acc i v,
  find (fun p => snd p =? 10)
    (combine (seq 0 (length (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left))))
             (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left))) = Some (i, v) ->
  pg_body n g left acc
  = gret gops (pg_upd g (Z.of_nat i + 1),
               acc ++ firstn (Z.to_nat (Z.of_nat i + 1)) (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left)),
               false).
Proof using.
  intros n g left acc i v H. unfold pg_body. cbv zeta. rewrite H. rewrite andb_false_r. reflexivity.
Qed.

Lemma pg_body_nf : forall n (g : G) left acc,
  find (fun p => snd p =? 10)
    (combine (seq 0 (length (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left))))
             (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left))) = None ->
  pg_body n g left acc
  = if negb (left - Z.min (x_have (g_x g)) left =? 0)
    then gzgets_loop gops gfuel n (pg_upd g (Z.min (x_have (g_x g)) left)) (left - Z.min (x_have (g_x g)) left)
           (acc ++ firstn (Z.to_nat (Z.min (x_have (g_x g)) left))
                     (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left)))
    else gret gops (pg_upd g (Z.min (x_have (g_x g)) left),
                    acc ++ firstn (Z.to_nat (Z.min (x_have (g_x g)) left))
                              (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left)), false).
Proof using.
  intros n g left acc H. unfold pg_body. cbv zeta. rewrite H. cbn [negb]. rewrite andb_true_r. reflexivity.
Qed.

(* (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzRU/PGets's model lemmas for the inlined skip loop are not needed: on UBSan gz_skip is a call, taken by its
   contract [SKIPC].) *)

(* ------------------------------------------------------------------------- *)
(* The handle after a step, a cleared seek, past = 1                         *)
(* ------------------------------------------------------------------------- *)

Ltac pg_rec g :=
  destruct g as [gself [gh gn gp] gmode gfd gpath gsize gwant gin gout gdirect gjunk ghow gagain gstart geof gpast glevel gstrategy
                 greset gskip gseek gerr gmsg [gsrc gain gnout gaout gz]];
  cbn [pg_upd set_pos set_have set_xnext set_x set_seek set_past g_self g_x g_mode g_fd g_path g_size g_want g_in g_out
       g_direct g_junk g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm s_src s_ain
       s_nout s_aout s_z x_have x_next x_pos] in *.

Lemma pg_upd_ok : forall (g : G) k, gz_ok g -> gz_er (Some g) -> g_mode g = GZ_READ ->
  0 < k <= x_have (g_x g) -> x_pos (g_x g) + k <= POS_MAX -> gz_ok (pg_upd g k).
Proof using.
  intros g k H Her Hm Hk Hp. destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & Hhv & _).
  unfold gz_ok, out_live in *. pg_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
  specialize (Hhv ltac:(lia)).
  refine (conj _ (conj _ (conj _ (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))); lia.
Qed.

Lemma pg_upd_er : forall (g : G) k, gz_er (Some g) -> g_mode g = GZ_READ -> 0 < k <= x_have (g_x g) ->
  gz_er (Some (pg_upd g k)).
Proof using.
  intros g k H Hm Hk g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16). clear H. pg_rec g.
  specialize (H5 ltac:(lia)).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12 (conj H13 (conj H14 (conj H15 H16))))))))))))))). intros _. lia.
Qed.

Lemma pg_upd_fields : forall (g : G) k inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  0 < k <= x_have (g_x g) ->
  gz_fields addr (pg_upd g k) inp outp (nxt + k) start skip ni no how eof past rst ao.
Proof using.
  intros g k inp outp nxt start skip ni no how eof past rst ao H Hm Hk.
  unfold gz_fields, out_live, comp_live in *. pg_rec g.
  destruct H as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  refine (conj F1 (conj F2 (conj _ (conj F4 (conj F5 (conj F6 (conj F7 F8))))))).
  intros Hol _. rewrite (F3 Hol (fun _ => ltac:(lia))). lia.
Qed.

Lemma pg_past_ok : forall g : G, gz_ok g -> gz_ok (set_past 1 g).
Proof using.
  intros g H. unfold gz_ok, out_live, in_int in *. pg_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj _ (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))); lia.
Qed.

Lemma pg_past_er : forall g : G, gz_er (Some g) -> gz_er (Some (set_past 1 g)).
Proof using. intros g H g1 E Hm. injection E as <-. pg_rec g. exact (H _ eq_refl Hm). Qed.

Lemma pg_past_fields : forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (set_past 1 g) inp outp nxt start skip ni no how eof 1 rst ao.
Proof using.
  intros g inp outp nxt start skip ni no how eof past rst ao H Hm.
  unfold gz_fields, out_live, comp_live in *. pg_rec g.
  destruct H as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  refine (conj F1 (conj F2 (conj F3 (conj _ (conj _ (conj F6 (conj F7 F8))))))).
  - intros Hm'. destruct (F4 Hm') as (E1 & E2 & E3 & _). exact (conj E1 (conj E2 (conj E3 eq_refl))).
  - intros Hne. exfalso. apply Hne. exact Hm.
Qed.

(** The head cells change (inside [(A, A + 136)]) to those of [g']: the handle is [g']. *)
Lemma pg_rel_hd : forall (st : St) (m m' : mem) (g g' : G) A nxt nxt' inp outp start skip ni no ti to how eof past
    past' rst ao pad0 pad1 p1 p2,
  A = addr (g_self g) -> gz_ok g' -> 0 < A -> A + GZ_STATE_SIZE < 2 ^ 63 -> s_ain (g_strm g) = 0 ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch [(A, A + 136)] m m' -> wmono usegs m m' ->
  rw_cells usegs m' A
    (gz_head (x_have (g_x g')) nxt' (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof past'
             (g_level g') (g_strategy g') rst skip (g_seek g') (g_err g') (msg_addr addr g') (pad0_14 g' pad0) pad1) ->
  gz_fields addr g' inp outp nxt' start skip ni no how eof past' rst ao ->
  s_ain (g_strm g') = 0 ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> s_z (g_strm g') = s_z (g_strm g) ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g ->
  gzh st m' A (Some g').
Proof using zri_frame zrd_frame.
  intros st m m' g g' A nxt nxt' inp outp start skip ni no ti to how eof past past' rst ao pad0 pad1 p1 p2
         Hfile Hok' HA HA63 Eain Hzs Hf Hmem Hz Hdisj Hrng MU WM GH Hf' Eain' Eself Ein Eout Epath Emsg Ez Esize Emode
         Edir.
  split; [split; [rewrite Eself; exact Hfile|]|].
  2: { intros g1 E. injection E as <-. exact (conj Hok' (conj HA HA63)). }
  rewrite Hfile in GH, Hzs, Hz, MU |- *.
  refine (gz_rel_hz usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
            m m' g g' nxt' inp outp start skip ni ni no ti to how eof past' rst ao pad0 pad1 p1 p2
            nxt start skip no how eof past rst ao Hf Hmem Hz Hdisj Hrng _ WM GH _ Hf' Eain' Eself Ein Eout Epath Emsg Ez
            Esize Emode Edir ltac:(eapply gz_live_fields; [exact Hf| exact Hf'| exact Emode])).
  - eapply munch_weaken; [|exact MU]. intros x Hx. unfold hz_iv in Hx. cbn [outside] in Hx |- *.
    destruct Hx as [Hx _]. split; [unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx; lia| exact I].
  - rewrite Eain'. rewrite Eain in Hzs. eapply rw_cells_transport; [exact Hzs| exact MU| exact WM|].
    cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia.
Qed.

Lemma pg_rd_same : forall (g g' : G) st, rd_ok rd_eof (Some g) st -> g_fd g' = g_fd g -> g_mode g' = g_mode g ->
  rd_ok rd_eof (Some g') st.
Proof using.
  intros g g' st H Efd Em g1 E Hm1. injection E as <-. rewrite Efd. rewrite Em in Hm1. exact (H g eq_refl Hm1).
Qed.

Lemma pg_used0 : forall g : G, g_seek g = 0 -> gz_used g = x_pos (g_x g).
Proof using. intros g H. unfold gz_used. rewrite H. cbn [Z.eqb]. lia. Qed.

Lemma pg_used_seek : forall g : G, g_seek g <> 0 -> gz_used g = x_pos (g_x g) + g_skip g.
Proof using. intros g H. unfold gz_used. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.

Lemma pg_gzf_away : forall (s : St) (m m' : mem) file (g : G) W,
  gzh s m file (Some g) -> src_ok g -> munch W m m' -> wmono usegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (gz_fp addr dblocks iblocks g) ->
  gzh s m' file (Some g).
Proof using zri_frame zrd_frame.
  intros s m m' file g W [[Hfile Hrel] Hok] Hs Hmu Hwm HW. split; [split; [exact Hfile|]| exact Hok].
  eapply (gz_rel_away_src usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame);
    [exact Hrel| exact Hfile| exact Hs| exact Hmu| exact Hwm| exact HW].
Qed.

Lemma pg_not_reading : forall g : G, not_reading g = true ->
  g_mode g <> GZ_READ \/ (g_err g <> 0 /\ g_err g <> -5 /\ g_again g = 0 /\ x_have (g_x g) = 0).
Proof using.
  intros g H. unfold not_reading, read_blocked in H. apply orb_true_iff in H. destruct H as [H|H].
  - left. intros E. rewrite E, Z.eqb_refl in H. discriminate H.
  - right. apply andb_true_iff in H. destruct H as [H H3]. apply andb_true_iff in H. destruct H as [H1 H2].
    apply negb_true_iff in H1. apply orb_false_iff in H1. destruct H1 as [H1 H1'].
    apply Z.eqb_neq in H1, H1'. apply Z.eqb_eq in H2, H3. unfold Z_OK, Z_BUF_ERROR in H1, H1'.
    split; [exact H1| split; [exact H1'| split; assumption]].
Qed.

Lemma pg_reading : forall g : G, not_reading g = false ->
  g_mode g = GZ_READ /\ (g_err g = 0 \/ g_err g = -5 \/ g_again g <> 0 \/ x_have (g_x g) <> 0).
Proof using.
  intros g H. unfold not_reading, read_blocked in H. apply orb_false_iff in H. destruct H as [H1 H2].
  apply negb_false_iff in H1. apply Z.eqb_eq in H1. split; [exact H1|].
  apply andb_false_iff in H2. destruct H2 as [H2|H2].
  - apply andb_false_iff in H2. destruct H2 as [H2|H2].
    + apply negb_false_iff in H2. apply orb_true_iff in H2. destruct H2 as [H2|H2]; apply Z.eqb_eq in H2;
        unfold Z_OK, Z_BUF_ERROR in H2; [left| right; left]; exact H2.
    + right; right; left. apply Z.eqb_neq in H2. exact H2.
  - right; right; right. apply Z.eqb_neq in H2. exact H2.
Qed.

(** The window memchr searches, the bytes copied, memchr's result. *)
Definition pg_w (g : G) (left : Z) : list Z := lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left).
Definition pg_n' (g : G) (left : Z) : Z :=
  match find_byte 10 (gz_bytes (pg_w g left)) with Some i => Z.of_nat i + 1 | None => Z.min (x_have (g_x g)) left end.
Definition pg_r (g : G) (left nxt : Z) : Z :=
  match find_byte 10 (gz_bytes (pg_w g left)) with Some i => nxt + Z.of_nat i | None => 0 end.

Lemma pg_n'_eq : forall (g : G) left nxt, 0 < nxt ->
  ugt_n' (pg_r g left nxt) nxt (Z.min (x_have (g_x g)) left) = pg_n' g left.
Proof using.
  intros g left nxt Hn. unfold ugt_n', pg_r, pg_n'. destruct (find_byte 10 (gz_bytes (pg_w g left))) as [i|].
  - replace (nxt + Z.of_nat i =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota. lia.
  - reflexivity.
Qed.

(** The search's facts: the index found is inside the window, the bytes copied are the window's first [n']. *)
Lemma pg_find_cases : forall (g : G) left,
  Forall (fun v => 0 <= v < 256) (pg_w g left) ->
  (exists i, find_byte 10 (gz_bytes (pg_w g left)) = Some i /\ (i < length (pg_w g left))%nat
             /\ find (fun p => snd p =? 10) (combine (seq 0 (length (pg_w g left))) (pg_w g left))
                = Some (i, nth i (pg_w g left) 0)
             /\ pg_n' g left = Z.of_nat i + 1)
  \/ (find_byte 10 (gz_bytes (pg_w g left)) = None
      /\ find (fun p => snd p =? 10) (combine (seq 0 (length (pg_w g left))) (pg_w g left)) = None
      /\ pg_n' g left = Z.min (x_have (g_x g)) left).
Proof using.
  intros g left Hw. pose proof (pg_find_bytes (pg_w g left) 0 Hw) as Ef. cbn [Nat.add] in Ef.
  unfold pg_n'. destruct (find_byte 10 (gz_bytes (pg_w g left))) as [i|] eqn:Eb.
  - left. exists i. split; [reflexivity|]. split.
    + destruct (find_byte_Some _ _ _ Eb) as (Hl & _). unfold gz_bytes in Hl. rewrite length_map in Hl. exact Hl.
    + split; [exact Ef| reflexivity].
  - right. split; [reflexivity|]. split; [exact Ef| reflexivity].
Qed.

Lemma pg_implM_of_evt : forall {X} (x : @M St X) s Q ms, evt usegs (fun ms' => implM usegs x s Q ms') ms ->
  implM usegs x s Q ms.
Proof using. intros X x s Q ms H. eapply implM_evt; [exact H|]. intros ms' H'. exact H'. Qed.

(** gzgets' return of NULL from its entry, the handle as it was: nothing written outside the free stack. *)
Lemma pg_ret_entry : forall (f : option G) file Bf n (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) c lo s m
    m' (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m (own f) sp tp lo -> match f with Some _ => gzh s m file f | None => True end -> api_ok f ->
  rd_ok rd_eof f s -> (forall g, f = Some g -> src_ok g) -> 0 <= n -> rd_arr usegs m Bf n ->
  (Bf + n <= lo \/ bv_unsigned sp <= Bf) -> munch [(lo, bv_unsigned sp)] m m' -> wmono usegs m m' ->
  mem_inv usegs m' -> frm0 fc ->
  gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [(Bf, Bf + n)] []
    (fun r : option G * option (list Z) => own (fst r))
    (fun r s' m' a0' => match fst r with Some _ => gzh s' m' file (fst r) | None => True end
       /\ gz_step f (fst r) n /\ api_ok (fst r) /\ rd_ok rd_eof (fst r) s'
       /\ match snd r with
          | None => a0' = wz 0
          | Some bs => a0' = wz Bf /\ bytes_at usegs m' Bf (gz_bytes (bs ++ [0]))
          end
       /\ rd_arr usegs m' Bf n)
    (f, None) s (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                         t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)).
Proof using zri_frame zrd_frame law_below LAWS client.
  intros f file Bf n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
         t3 t4 t5 t6 F fc Henv Hgf Hapi Hrok Hsrc Hn [bs [Hbl Hbs]] HBfs MU WM MI Hfc. laws.
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own f)) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  destruct (Lown c s m m' _ sp tp lo Henv MU' WM MI) as [Henv' Hfr'].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [exact Henv'|]. split; [exact (Lmono c s s m m' sp sp [] _ Hfr' ltac:(lia) (fun x _ => I))|].
  split; [apply keeps_nil|].
  cbn [fst snd]. split.
  { destruct f as [g|]; [|exact I].
    change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
    eapply pg_gzf_away; [exact Hgf| exact (Hsrc g eq_refl)| exact MU| exact WM|].
    eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I]. }
  split; [exact (gz_step_same f n Hn)|]. split; [exact Hapi|]. split; [exact Hrok|]. split; [reflexivity|].
  exists bs. split; [exact Hbl|]. eapply u8arr_transport; [exact Hbs| exact MU| exact WM|].
  cbn [disjoint_from]. split; [rewrite Hbl; lia| exact I].
Qed.

(* ------------------------------------------------------------------------- *)
(* The paths                                                                 *)
(* ------------------------------------------------------------------------- *)

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g0 : G).
Variables (A Bf len0 : Z).
Hypothesis HenvE : env c sE mE (own (Some g0)) sp tp lo.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGzgets.
Hypothesis HspE : bv_unsigned sp mod 16 = 0.
Hypothesis Hlo0 : 0x3fae0 <= lo.
Hypothesis Hsp63 : bv_unsigned sp < 2 ^ 63.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis HA0 : 0 < A.
Hypothesis HBf : 0 < Bf.
Hypothesis HBf63 : Bf + len0 < 2 ^ 63.
Hypothesis Hlen0 : 1 <= len0 < 2 ^ 31.
Hypothesis HBfs : Bf + len0 <= lo \/ bv_unsigned sp <= Bf.
Hypothesis HU : gz_used g0 + len0 <= POS_MAX.
Hypothesis Hm0 : g_mode g0 = GZ_READ.

Local Notation Q := (gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo
                       [(Bf, Bf + len0)] [] (fun r : option G * option (list Z) => own (fst r))
                       (fun r s' m' a0' => match fst r with Some _ => gzh s' m' A (fst r) | None => True end
                          /\ gz_step (Some g0) (fst r) len0 /\ api_ok (fst r) /\ rd_ok rd_eof (fst r) s'
                          /\ match snd r with
                             | None => a0' = wz 0
                             | Some bs => a0' = wz Bf /\ bytes_at usegs m' Bf (gz_bytes (bs ++ [0]))
                             end
                          /\ rd_arr usegs m' Bf len0)).

Lemma pg_sp' : bv_unsigned (wz (bv_unsigned sp + -96)) = bv_unsigned sp - 96.
Proof using Hsp63 Hlo0 HlenE lo Hs96 stack_of. rewrite unsigned_lit; lia. Qed.

Lemma pg_sp_mod : bv_unsigned (wz (bv_unsigned sp + -96)) mod 16 = 0.
Proof using Hsp63 Hlo0 HspE HlenE lo Hs96 stack_of.
  rewrite pg_sp'. rewrite <- (Z.mod_add (bv_unsigned sp - 96) 6 16) by lia.
  replace (bv_unsigned sp - 96 + 6 * 16) with (bv_unsigned sp) by lia. exact HspE.
Qed.

(** In gzgets' body: what the gz layer owns at the frame's sp, the client framed since the entry, the frame, the
    handle, the caller's buffer its own. *)
Definition pg_inv (st : St) (m : mem) (g : G) : Prop :=
  env c st m (own (Some g)) (wz (bv_unsigned sp + -96)) tp lo /\ frame c sE st mE m sp [(Bf, Bf + len0)]
  /\ ugt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 /\ gzh st m A (Some g) /\ gz_er (Some g)
  /\ g_mode g = GZ_READ /\ rd_ok rd_eof (Some g) st /\ client c st sp Bf len0.

Lemma pg_stk : forall st m g, pg_inv st m g -> stk usegs m lo (bv_unsigned sp + -96) /\ mem_inv usegs m.
Proof using Hsp63 Hlo0 HlenE LAWS Hs96 stack_of.
  intros st m g (Henv & _). laws. split.
  - pose proof (Lstk _ _ _ _ _ _ _ Henv) as S. rewrite pg_sp' in S.
    replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) in S by lia. exact S.
  - exact (Lmi _ _ _ _ _ _ _ Henv).
Qed.

Lemma pg_env_sp : forall st m g, pg_inv st m g -> env c st m (own (Some g)) sp tp lo.
Proof using Hsp63 Hlo0 HlenE HenvE g0 LAWS Hs96 stack_of.
  intros st m g Hinv. destruct (pg_stk st m g Hinv) as [STK _]. destruct Hinv as (Henv & _ & [j FR] & _). laws.
  pose proof (pf_frame_stk m lo (bv_unsigned sp) 96 _ STK FR eq_refl ltac:(lia)) as STKt.
  exact (Lpop c st m _ sp (wz (bv_unsigned sp + -96)) tp lo sE mE _ Henv HenvE ltac:(rewrite pg_sp'; lia)
           ltac:(rewrite pg_sp'; exact STKt)).
Qed.

Lemma pg_sep : forall st m g, pg_inv st m g ->
  Forall (fun iv => Bf + len0 <= fst iv \/ snd iv <= Bf) (gz_fp addr dblocks iblocks g).
Proof using Hsp63 Hlo0 HlenE HenvE g0 LAWS Hs96 stack_of.
  intros st m g Hinv. pose proof (pg_env_sp st m g Hinv) as Hsp. destruct Hinv as (_ & _ & _ & _ & _ & _ & _ & Hcl).
  laws. exact (Lcsep _ _ _ _ _ _ _ _ _ Hsp Hcl).
Qed.

Lemma pg_sepA : forall st m g, pg_inv st m g -> Bf + len0 <= A \/ A + GZ_STATE_SIZE <= Bf.
Proof using Hsp63 Hlo0 HlenE HenvE g0 LAWS Hs96 stack_of.
  intros st m g Hinv. pose proof (pg_sep st m g Hinv) as Hsep. destruct Hinv as (_ & _ & _ & [[Hfile _] _] & _).
  rewrite Forall_forall in Hsep. pose proof (Hsep _ (in_gzfp_self addr dblocks iblocks g)) as D. cbn [fst snd] in D.
  rewrite <- Hfile in D. exact D.
Qed.

(** gz_fetch returned: the invariant for its handle, the caller's buffer untouched. *)
Lemma pg_fetch_ret : forall st st' m m' g g',
  pg_inv st m g -> frame c st st' m m' (wz (bv_unsigned sp + -96)) [] ->
  env c st' m' (own (Some g')) (wz (bv_unsigned sp + -96)) tp lo ->
  gzh st' m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st' ->
  pg_inv st' m' g' /\ (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m' x = m x).
Proof using Hsp63 Hlo0 HlenE CLAWS LAWS Hs96 stack_of.
  intros st st' m m' g g' (Henv & Hfr & [j FR] & _ & _ & _ & _ & Hcl) Hfr' Henv' Hgf' Her' Hm' Hrok'. laws.
  pose proof (Lmono c st st' m m' sp (wz (bv_unsigned sp + -96)) [] [] Hfr' ltac:(rewrite pg_sp'; lia) (fun x H => H))
    as Fr0.
  split; [|intros x Hx; exact (pg_client_keep c st st' m m' sp [] Bf len0 x Fr0 Hcl Hx I)].
  refine (conj Henv' (conj _ (conj _ (conj Hgf' (conj Her' (conj Hm' (conj Hrok' _))))))).
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st' m m' sp (wz (bv_unsigned sp + -96)) [] [(Bf, Bf + len0)] Hfr'
                                            ltac:(rewrite pg_sp'; lia) (fun x _ => I))).
  - exists j. eapply pa_rw_cells_eq; [exact FR|]. intros x Hx. eapply Labove; [exact Hfr'| rewrite pg_sp'; lia| exact I].
  - exact (pg_client_frame c st st' m m' sp [] Bf len0 Fr0 Hcl).
Qed.

(** A write inside the caller's buffer: [env] and the client framed. *)
Lemma pg_cpy_env : forall st m m' g E n, pg_inv st m g -> munch [(E, E + n)] m m' -> wmono usegs m m' ->
  mem_inv usegs m' -> Bf <= E -> E + n <= Bf + len0 ->
  env c st m' (own (Some g)) (wz (bv_unsigned sp + -96)) tp lo /\ frame c sE st mE m' sp [(Bf, Bf + len0)].
Proof using Hsp63 Hlo0 HspE HlenE HenvE g0 LAWS Hs96 stack_of.
  intros st m m' g E n Hinv MU WM MI H1 H2. pose proof (pg_env_sp st m g Hinv) as Hsp.
  destruct Hinv as (_ & Hfr & _ & _ & _ & _ & _ & Hcl). laws.
  assert (MU' : munch [(Bf, Bf + len0)] m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [lia| exact I]. }
  destruct (Lcw c st m m' _ sp tp lo Bf len0 Hsp Hcl MU' WM MI) as [Henv1 Hfr1].
  split.
  - eapply Lpush; [exact Henv1| rewrite pg_sp'; lia| apply munch_refl| apply wmono_refl| exact MI].
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1).
Qed.

Lemma pg_munch_head : forall m m' g, A = addr (g_self g) -> munch [(A, A + 136)] m m' ->
  forall o, munch ((lo, o) :: fp_of addr (own (Some g))) m m'.
Proof using sp.
  intros m m' g Hfile MU o. eapply munch_weaken; [|exact MU]. intros x Hx.
  cbn [outside fp_of map owned gz_allocs fst snd] in Hx |- *. destruct Hx as [_ [Hx _]]. rewrite <- Hfile in Hx.
  split; [unfold GZ_STATE_SIZE in Hx; lia| exact I].
Qed.

(** A head write (or none) between calls: the invariant for the new handle. *)
Lemma pg_inv_head : forall st m m' g g', pg_inv st m g -> munch [(A, A + 136)] m m' -> wmono usegs m m' ->
  mem_inv usegs m' -> ugt_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  own (Some g') = own (Some g) -> pg_inv st m' g'.
Proof using Hsp63 Hlo0 HlenE LAWS Hs96 stack_of.
  intros st m m' g g' (Henv & Hfr & _ & Hgf & _ & _ & _ & Hcl) MU WM MI FR Hgf' Her' Hm' Hrok' Eo. laws.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ _ tp lo Henv (pg_munch_head m m' g Hfile MU _) WM MI) as [Henv1 Hfr1].
  refine (conj _ (conj _ (conj FR (conj Hgf' (conj Her' (conj Hm' (conj Hrok' Hcl))))))).
  - rewrite Eo. exact Henv1.
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp (wz (bv_unsigned sp + -96)) [] [(Bf, Bf + len0)] Hfr1
                                            ltac:(rewrite pg_sp'; lia) (fun x _ => I))).
Qed.

Lemma pg_inv_same : forall st m m' g, pg_inv st m g -> munch [] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  ugt_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> pg_inv st m' g.
Proof using Hsp63 Hlo0 HlenE zri_frame zrd_frame LAWS Hs96 stack_of.
  intros st m m' g Hinv MU WM MI FR. pose proof Hinv as (_ & _ & _ & Hgf & Her & Hm & Hrok & _).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  eapply pg_inv_head; [exact Hinv| | exact WM| exact MI| exact FR| | exact Her| exact Hm| exact Hrok| reflexivity].
  - eapply munch_weaken; [|exact MU]. intros x _. exact I.
  - eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf| exact Eain| exact MU| exact WM|].
    apply Forall_forall. intros iv _. exact I.
Qed.

(** The handle's fd is the entry's, its position no lower (gz_step's fd and x.pos conjuncts). *)
Definition pg_from (g : G) : Prop := g_fd g = g_fd g0 /\ x_pos (g_x g0) <= x_pos (g_x g).

(** gzgets' return of NULL after writes inside the state block (or none). *)
Lemma pg_exit_none : forall st m m' g g' W (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  pg_inv st m g -> munch W m m' -> sub_fp W [(A, A + GZ_STATE_SIZE)] -> wmono usegs m m' -> mem_inv usegs m' ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  own (Some g') = own (Some g) -> gz_used g' <= gz_used g0 + len0 -> pg_from g' -> rd_arr usegs m' Bf len0 ->
  frm0 fc ->
  Q (Some g', None) st (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)).
Proof using Hm0 Hsp63 Hlo0 HlenE HenvE LAWS Hs96 stack_of.
  intros st m m' g g' W t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hinv MU Hsub WM MI Hgf' Her' Hm' Hrok' Eo Hused
         [Hfd' Hxp'] Harr Hfc.
  pose proof (pg_env_sp st m g Hinv) as Hsp. destruct Hinv as (_ & Hfr & _ & Hgf & _). laws.
  destruct Hgf as [[Hfile _] _].
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. apply Hsub. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    split; [|exact I]. rewrite Hfile. exact (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g) Hx). }
  destruct (Lown c st m m' _ sp tp lo Hsp MU' WM MI) as [Henv1 Hfr1].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [cbn [fst]; rewrite Eo; exact Henv1|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp sp [] [(Bf, Bf + len0)] Hfr1 ltac:(lia)
                                                  (fun x _ => I)))|].
  split; [apply keeps_nil|].
  cbn [fst snd]. split; [exact Hgf'|]. split.
  { split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
    split; [rewrite Hm', Hm0; reflexivity|]. split; [exact Hfd'|]. split; [lia| lia]. }
  split; [exact (pf_api_read g' Her' Hm')|]. split; [exact Hrok'|]. split; [reflexivity| exact Harr].
Qed.

(** gzgets' return of buf after the NUL write in the caller's buffer. *)
Lemma pg_exit_str : forall st m m' g bs (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  pg_inv st m g -> munch [(Bf, Bf + len0)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  bytes_at usegs m' Bf (gz_bytes (bs ++ [0])) -> rd_arr usegs m' Bf len0 -> gz_used g <= gz_used g0 + len0 ->
  pg_from g -> frm0 fc ->
  Q (Some g, Some bs) st (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz Bf) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)).
Proof using Hm0 Hsp63 Hlo0 HlenE HenvE zri_frame zrd_frame LAWS Hs96 stack_of.
  intros st m m' g bs t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hinv MU WM MI Hb Harr Hused [Hfd' Hxp'] Hfc.
  pose proof (pg_env_sp st m g Hinv) as Hsp. pose proof (pg_sep st m g Hinv) as Hsep.
  destruct Hinv as (_ & Hfr & _ & Hgf & Her & Hm & Hrok & Hcl). laws.
  destruct (Lcw c st m m' _ sp tp lo Bf len0 Hsp Hcl MU WM MI) as [Henv1 Hfr1].
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [exact Henv1|]. split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)|]. split; [apply keeps_nil|].
  cbn [fst snd]. split.
  { eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf| exact Eain| exact MU| exact WM|].
    eapply Forall_impl; [|exact Hsep]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I]. }
  split.
  { split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
    split; [rewrite Hm, Hm0; reflexivity|]. split; [exact Hfd'|]. split; [lia| lia]. }
  split; [exact (pf_api_read g Her Hm)|]. split; [exact Hrok|]. split; [split; [reflexivity| exact Hb]| exact Harr].
Qed.

(** gzgets' return of NULL right after a segment that writes nothing: the handle as it is. *)
Lemma pg_exit_same : forall st m m' g (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  pg_inv st m g -> munch [] m m' -> wmono usegs m m' -> mem_inv usegs m' -> gz_used g <= gz_used g0 + len0 ->
  pg_from g -> rd_arr usegs m Bf len0 -> frm0 fc ->
  Q (Some g, None) st (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)).
Proof using Hm0 Hsp63 Hlo0 HlenE HenvE zri_frame zrd_frame LAWS Hs96 stack_of.
  intros st m m' g t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hinv MU WM MI Hused Hfrom [bs [Hbl Hbs]] Hfc.
  pose proof Hinv as (_ & _ & _ & Hgf & Her & Hm & Hrok & _).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  eapply (pg_exit_none st m m' g g []); [exact Hinv| exact MU| intros x _; exact I| exact WM| exact MI| | exact Her|
                                        exact Hm| exact Hrok| reflexivity| exact Hused| exact Hfrom| | exact Hfc].
  - eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf| exact Eain| exact MU| exact WM|].
    apply Forall_forall. intros iv _. exact I.
  - exists bs. split; [exact Hbl| eapply u8arr_transport; [exact Hbs| exact MU| exact WM| exact I]].
Qed.

(** At the NUL store (0x19010) with [acc] (not empty) read: the NUL after the bytes, and buf. *)
Lemma pg_nul_exit : forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte) (bp : Z)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x21 x22 x23 x24 x25 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  bp = Bf + zlen acc -> pg_inv st m g -> 0 <= zlen acc <= len0 - 1 ->
  u8arr usegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr usegs m (Bf + zlen acc) rest ->
  gz_used g <= gz_used g0 + len0 -> pg_from g -> frm0 fc ->
  evt usegs (Q (Some g, Some acc) st)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             x18 x19 (wz bp) x21 x22 x23 x24 x25 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_NUL) fc None m (seg_rom usegs)).
Proof using Hm0 HBfs Hlen0 HBf63 HBf Hsp63 Hlo0 HlenE HenvE zri_frame zrd_frame LAWS Hs96 stack_of.
  intros g st m acc rest bp ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x21 x22 x23 x24 x25 t3 t4 t5 t6 F fc
         Ebp Hinv Hacc Hb Hrl Hu Hused Hfrom Hfc. subst bp.
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  assert (Hall : Z.of_nat (length (gz_bytes acc ++ rest)) = len0)
    by (rewrite length_app, Nat2Z.inj_add, pg_len_gz_bytes; lia).
  assert (U : u8arr usegs m Bf (gz_bytes acc ++ rest))
    by (apply pr_u8arr_app; [exact Hb| rewrite pg_len_gz_bytes; exact Hu]).
  eapply evt_mono.
  { eapply ugx_nul with (A := A) (lo := lo) (Bf := Bf) (i := zlen acc) (bs := gz_bytes acc ++ rest);
      first [exact FR | exact STK | exact U | exact MI | (rewrite Hall; exact HBfs) | lia]. }
  intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & U').
  rewrite Hall in MU.
  destruct (pg_nul_bytes m' Bf acc rest ltac:(lia) U') as [Hnb Hna].
  eapply (pg_exit_str st m m' g acc); [exact Hinv| exact MU| exact WM| exact MI'| exact Hnb| | exact Hused|
                                      exact Hfrom| exact Hfc].
  replace len0 with (zlen acc + Z.of_nat (length rest)) by lia. exact Hna.
Qed.

(** The exit (0x1900c) with [acc] read: NULL when nothing was copied, else the NUL after the bytes and buf. *)
Lemma pg_exit_bytes : forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte) (bp : Z) (b : bool)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x21 x22 x23 x24 x25 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  bp = Bf + zlen acc -> pg_inv st m g -> zlen acc <= len0 - 1 ->
  u8arr usegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr usegs m bp rest ->
  gz_used g <= gz_used g0 + len0 -> pg_from g -> frm0 fc ->
  implM usegs (pg_kl (g, acc, b)) st Q
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             x18 x19 (wz bp) x21 x22 x23 x24 x25 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_EXIT) fc None m (seg_rom usegs)).
Proof using Hm0 HBfs Hlen0 HBf63 HBf Hsp63 Hlo0 HlenE HenvE zri_frame zrd_frame LAWS Hs96 stack_of gret_mret.
  intros g st m acc rest bp b ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x21 x22 x23 x24 x25 t3 t4 t5 t6 F fc
         Ebp Hinv Hacc Hb Hrl Hu Hused Hfrom Hfc. subst bp.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  unfold pg_kl. cbv beta iota.
  destruct acc as [|a acc'].
  - (* nothing copied: NULL *)
    apply pg_implM_gret.
    replace (Bf + zlen (@nil Z)) with Bf by (unfold zlen; cbn; lia).
    eapply evt_mono.
    { eapply ugx_null with (A := A) (lo := lo); first [exact FR | exact STK | exact MI | lia]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & _).
    eapply (pg_exit_none st m m' g g []); [exact Hinv| exact MU| intros x _; exact I| exact WM| exact MI'| | exact Her|
                                          exact Hm| exact Hrok| reflexivity| exact Hused| exact Hfrom| | exact Hfc].
    + eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf| exact Eain| exact MU| exact WM|].
      apply Forall_forall. intros iv _. exact I.
    + exists (gz_bytes [] ++ rest). split; [rewrite length_app, Nat2Z.inj_add, pg_len_gz_bytes; lia|].
      apply pr_u8arr_app.
      * eapply u8arr_transport; [exact Hb| exact MU| exact WM| exact I].
      * rewrite pg_len_gz_bytes. eapply u8arr_transport; [exact Hu| exact MU| exact WM| exact I].
  - (* bytes copied: the NUL, buf *)
    apply pg_implM_gret.
    eapply evt_cut.
    { eapply ugx_to_nul with (A := A) (lo := lo)
        (P := fun m1 => u8arr usegs m1 Bf (gz_bytes (a :: acc')) /\ u8arr usegs m1 (Bf + zlen (a :: acc')) rest);
        first [exact FR | exact STK | exact (conj Hb Hu) | exact MI | (unfold zlen; cbn [length]; lia) | lia]. }
    intros ms1 (u0 & u1 & u2 & u3 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y19 & y20 & y21 & y22 & y23 & y24 & y25 &
                u4 & u5 & u6 & u7 & m1 & -> & FR1 & STK1 & [Hb1 Hu1] & MU1 & WM1 & MI1).
    pose proof (pg_inv_same st m m1 g Hinv MU1 WM1 MI1 FR1) as Hinv1.
    eapply (pg_nul_exit g st m1 (a :: acc') rest); [reflexivity| exact Hinv1| unfold zlen in *; cbn [length] in *; lia| exact Hb1|
                                                  exact Hrl| exact Hu1| exact Hused| exact Hfrom| exact Hfc].
Qed.

(** len = 1: the NUL at buf, the empty string. *)
Lemma pg_one_exit : forall (g : G) (st : St) (m : mem)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x21 x22 x23 x24 x25 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  pg_inv st m g -> len0 = 1 -> rd_arr usegs m Bf len0 -> gz_used g <= gz_used g0 + len0 -> pg_from g -> frm0 fc ->
  evt usegs (Q (Some g, Some []) st)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz 1) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             x18 x19 (wz Bf) x21 x22 x23 x24 x25 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_NUL) fc None m (seg_rom usegs)).
Proof using Hm0 HBfs Hlen0 HBf63 HBf Hsp63 Hlo0 HlenE HenvE zri_frame zrd_frame LAWS Hs96 stack_of.
  intros g st m ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x21 x22 x23 x24 x25 t3 t4 t5 t6 F fc
         Hinv E1 [bs [Hbl Hbs]] Hused Hfrom Hfc.
  replace (wz 1) with (wz len0) by (rewrite E1; reflexivity).
  eapply (pg_nul_exit g st m [] bs Bf);
    [unfold zlen; cbn; lia| exact Hinv| unfold zlen; cbn; lia|
     change (gz_bytes []) with (@nil byte); apply pg_u8arr_nil; lia| unfold zlen; cbn; lia|
     replace (Bf + zlen (@nil Z)) with Bf by (unfold zlen; cbn; lia); exact Hbs| exact Hused| exact Hfrom| exact Hfc].
Qed.

(** One round with bytes in out: memchr for the newline in [n = min(x.have, left)] bytes, memcpy of the [n'] bytes
    through it to the caller's buffer; on to memcpy's return with what holds there. *)
Lemma pg_chr_cpy : forall (P : machine_state -> Prop) (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte)
    (left : Z) (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x25 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  left = len0 - 1 - zlen acc -> 0 < left -> pg_inv st m g -> x_have (g_x g) <> 0 ->
  u8arr usegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr usegs m (Bf + zlen acc) rest ->
  Forall (fun v => 0 <= v < 256) (b_data (g_out g)) ->
  (forall (m2 : mem) (nxt : Z) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
     pg_inv st m2 g -> (forall p, b_ptr (g_out g) = Some p -> nxt = addr p + x_next (g_x g)) ->
     0 < nxt -> nxt + Z.min (x_have (g_x g)) left < 2 ^ 63 -> 0 < pg_n' g left <= Z.min (x_have (g_x g)) left ->
     zlen (pg_w g left) = Z.min (x_have (g_x g)) left ->
     u8arr usegs m2 Bf (gz_bytes (acc ++ firstn (Z.to_nat (pg_n' g left)) (pg_w g left))) ->
     u8arr usegs m2 (Bf + zlen acc + pg_n' g left) (skipn (Z.to_nat (pg_n' g left)) rest) ->
     P (MS (mkR (wz UPC_GGT_CPY) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
                (wz (Bf + zlen acc)) (wz (pg_r g left nxt)) (wz (pg_n' g left)) (wz nxt) (wz left) (wz (-1))
                (wz (Z.min (x_have (g_x g)) left)) (wz (pg_n' g left)) s11 t3 t4 t5 t6)
           F (wz UPC_GGT_CPY) fc None m2 (seg_rom usegs))) ->
  evt usegs P
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             (wz (Bf + zlen acc)) x19 x20 x21 (wz left) (wz (-1)) (wz (x_have (g_x g))) x25 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_BODY) fc None m (seg_rom usegs)).
Proof using HBfs Hlen0 HBf63 HBf Hsp63 Hlo0 HspE HlenE HenvE g0 zri_frame zrd_frame LAWS Hs96 stack_of.
  intros P g st m acc rest left ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x25 t3 t4 t5 t6 F fc
         Elf Hlf Hinv Hh Hb Hrl Hu Hrange K.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  pose proof (pg_sep st m g Hinv) as Hsep.
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _ & Hhv & Hsize & Hwant & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & ?Hag).
  specialize (Hhv Hh).
  assert (HS : 0 < g_size g < 2 ^ 30) by (destruct Hsize as [E|E]; lia).
  assert (Hol : out_live g) by (split; [lia| left; exact Hm]).
  pose proof Hfields as (_ & Fout & Fnxt & _).
  destruct (Fout Hol) as (po & Eout & Eoutp).
  pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
  pose proof Hmem as (_ & Hmout & _). pose proof (Hmout Hol) as Hob.
  assert (Elo : zlen (b_data (g_out g)) = 2 * g_size g) by (rewrite (Ok23 Hol), Hm; reflexivity).
  assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
  { apply in_gzfp_owned. apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [lia| exact Eout]. }
  pose proof Hsep as Hsep'. rewrite Forall_forall in Hsep'. pose proof (Hsep' _ Hpo) as Dpo. cbn [fst snd] in Dpo.
  pose proof Hrng as Hrng'. rewrite Forall_forall in Hrng'. pose proof (Hrng' _ Hpo) as Rpo. cbn [fst snd] in Rpo.
  pose proof (pg_sepA st m g Hinv) as DA.
  set (n0 := Z.min (x_have (g_x g)) left) in *.
  assert (Hn0 : 0 < n0 <= x_have (g_x g) /\ n0 <= left) by (unfold n0; lia).
  assert (Hwl : zlen (pg_w g left) = n0) by (unfold pg_w; fold n0; apply pr_lsub_len; lia).
  assert (Hwlen : length (gz_bytes (pg_w g left)) = Z.to_nat n0) by (unfold gz_bytes; rewrite length_map; unfold zlen in Hwl; lia).
  assert (Hsrc : bytes_at usegs m nxt (gz_bytes (pg_w g left))).
  { rewrite Enxt. unfold pg_w, lsub, gz_bytes. fold n0. rewrite <- firstn_map, <- skipn_map.
    apply pr_bytes_sub; [exact (proj1 Hob)| lia| lia|]. rewrite length_map. unfold zlen in Elo. lia. }
  assert (Hwr : Forall (fun v => 0 <= v < 256) (pg_w g left)) by (apply pg_forall_lsub; exact Hrange).
  (* the result of the search *)
  assert (Hrr : pg_r g left nxt = 0 \/ nxt <= pg_r g left nxt < nxt + n0).
  { unfold pg_r. destruct (find_byte 10 (gz_bytes (pg_w g left))) as [i|] eqn:Eb; [right| left; reflexivity].
    destruct (find_byte_Some _ _ _ Eb) as (Hl & _). rewrite Hwlen in Hl. lia. }
  assert (Hn' : 0 < pg_n' g left <= n0).
  { unfold pg_n'. destruct (find_byte 10 (gz_bytes (pg_w g left))) as [i|] eqn:Eb; [|fold n0; lia].
    destruct (find_byte_Some _ _ _ Eb) as (Hl & _). rewrite Hwlen in Hl. lia. }
  (* memchr(x.next, '\n', n) *)
  eapply evt_cut.
  { eapply ugl_to_memchr with (A := A) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g)))
      (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (how := how)
      (start := start) (eof := eof) (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip)
      (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1) (str := Bf) (bp := Bf + zlen acc)
      (left := left);
      first [exact Hhead | lia]. }
  intros ms1 (u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & ->).
  fold n0.
  unfold UGG_MEMCHR.
  eapply evt_cut.
  { eapply memchr_z_u with (P := nxt) (c := 10) (n := Z.to_nat n0) (buf := gz_bytes (pg_w g left));
      [exact Hsrc| rewrite Hwlen; lia| lia| rewrite unsigned_lit by lia; reflexivity|
       rewrite unsigned_lit by lia; reflexivity| rewrite unsigned_lit by lia; lia| exact MI]. }
  intros ms2 (v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m1 & -> & MU1 & WM1 & MI1 & Hsrc1).
  rewrite ret_pc_even by (unfold UPC_GGT_CHR; lia).
  assert (Er : memchr_res nxt 10 (Z.of_nat (Z.to_nat n0)) (gz_bytes (pg_w g left)) = pg_r g left nxt).
  { unfold memchr_res, pg_r. rewrite Nat2Z.id. rewrite firstn_all2 by lia. reflexivity. }
  rewrite Er.
  (* memcpy(bp, x.next, n') *)
  eapply evt_cut.
  { eapply ugl_to_memcpy with (A := A) (str := Bf) (bp := Bf + zlen acc) (left := left) (n := n0) (nxt := nxt)
      (r := pg_r g left nxt); lia. }
  intros ms3 (y0 & y1 & y2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & ->).
  assert (En' : ugt_n' (pg_r g left nxt) nxt n0 = pg_n' g left) by (apply pg_n'_eq; lia).
  rewrite En'.
  pose proof (pg_inv_same st m m1 g Hinv MU1 WM1 MI1
                ltac:(exists j; eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| exact I])) as Hinv1.
  assert (Hu1 : u8arr usegs m1 (Bf + zlen acc) rest) by (eapply u8arr_transport; [exact Hu| exact MU1| exact WM1| exact I]).
  assert (Hb1 : u8arr usegs m1 Bf (gz_bytes acc)) by (eapply u8arr_transport; [exact Hb| exact MU1| exact WM1| exact I]).
  destruct (pr_u8arr_split m1 (Bf + zlen acc) rest (pg_n' g left) Hu1 ltac:(lia)) as [Hdst Hrest].
  assert (Hsrc2 : bytes_at usegs m1 nxt (gz_bytes (firstn (Z.to_nat (pg_n' g left)) (pg_w g left)))).
  { unfold gz_bytes. rewrite <- firstn_map. pose proof Hsrc1 as H. unfold gz_bytes in H.
    rewrite <- (firstn_skipn (Z.to_nat (pg_n' g left)) (map (Z_to_bv 8) (pg_w g left))) in H.
    apply bytes_at_app in H. exact (proj1 H). }
  assert (Hsl : length (gz_bytes (firstn (Z.to_nat (pg_n' g left)) (pg_w g left))) = Z.to_nat (pg_n' g left)).
  { unfold gz_bytes. rewrite length_map, length_firstn. unfold zlen in Hwl. lia. }
  unfold UGG_MEMCPY.
  eapply evt_cut.
  { eapply memcpy_spec_u with (src := gz_bytes (firstn (Z.to_nat (pg_n' g left)) (pg_w g left)))
      (junk := firstn (Z.to_nat (pg_n' g left)) rest).
    - rewrite unsigned_lit by lia. exact Hsrc2.
    - rewrite unsigned_lit by lia. exact Hsl.
    - rewrite !unsigned_lit by lia. exact Hdst.
    - rewrite !unsigned_lit by lia. lia.
    - exact MI1. }
  intros ms4 (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 & Hc2 & _).
  rewrite ret_pc_even by (unfold UPC_GGT_CPY; lia).
  rewrite !unsigned_lit in MU2, Hc2 by lia.
  destruct (pg_cpy_env st m1 m2 g (Bf + zlen acc) (pg_n' g left) Hinv1 MU2 WM2 MI2 ltac:(lia) ltac:(lia)) as [Henv2 Hfr2].
  apply evt_done. apply K.
  - refine (conj Henv2 (conj Hfr2 (conj _ (conj _ (conj Her (conj Hm (conj Hrok Hcl))))))).
    + exists j. eapply rw_cells_transport; [eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| exact I]|
                                           exact MU2| exact WM2|].
      cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I].
    + eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| eapply pa_gzf_away; [exact zrd_frame| exact zri_frame|
                           exact Hgf0| exact Eain| exact MU1| exact WM1| apply Forall_forall; intros iv _; exact I]|
                           exact Eain| exact MU2| exact WM2|].
      apply Forall_forall. intros [x y] Hxy. pose proof (Hsep' _ Hxy) as D. cbn [fst snd] in D |- *.
      cbn [disjoint_from]. split; [lia| exact I].
  - intros p Ep. rewrite Eout in Ep. injection Ep as <-. rewrite Enxt, Eoutp. reflexivity.
  - rewrite Enxt, Eoutp. lia.
  - rewrite Enxt, Eoutp. lia.
  - exact Hn'.
  - exact Hwl.
  - rewrite pg_gz_bytes_app. apply pr_u8arr_app.
    + eapply u8arr_transport; [exact Hb1| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [|exact I].
      rewrite pg_len_gz_bytes. lia.
    + rewrite pg_len_gz_bytes. exact (u8arr_of_rw_cells usegs m2 _ _ _ Hc2).
  - eapply u8arr_transport; [exact Hrest| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [lia| exact I].
Qed.


(** gz_fetch keeps the caller's buffer: its arrays stay. *)
Lemma pg_rd_arr_keep : forall (m m' : mem), (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m' x = m x) ->
  rd_arr usegs m Bf len0 -> rd_arr usegs m' Bf len0.
Proof using Hlo0 HlenE lo sp Hs96 stack_of.
  intros m m' E [bs [Hl Hbs]]. exists bs. split; [exact Hl|]. apply (pg_u8arr_agree m m'); [exact Hbs|].
  intros x Hx. apply E. lia.
Qed.

Lemma pg_arr_keep : forall (m m' : mem) acc rest, (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m' x = m x) ->
  zlen acc <= len0 -> Z.of_nat (length rest) = len0 - zlen acc ->
  u8arr usegs m Bf (gz_bytes acc) -> u8arr usegs m (Bf + zlen acc) rest ->
  u8arr usegs m' Bf (gz_bytes acc) /\ u8arr usegs m' (Bf + zlen acc) rest.
Proof using Hlo0 HlenE lo sp Hs96 stack_of.
  intros m m' acc rest E Hz Hl H1 H2. assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia). split.
  - apply (pg_u8arr_agree m m'); [exact H1|]. intros x Hx. apply E. rewrite pg_len_gz_bytes in Hx. lia.
  - apply (pg_u8arr_agree m m'); [exact H2|]. intros x Hx. apply E. lia.
Qed.

(** A head write keeps the caller's buffer. *)
Lemma pg_arr_head : forall st m m' g a bs, pg_inv st m g -> munch [(A, A + 136)] m m' -> wmono usegs m m' ->
  Bf <= a -> a + Z.of_nat (length bs) <= Bf + len0 -> u8arr usegs m a bs -> u8arr usegs m' a bs.
Proof using Hsp63 Hlo0 HspE HlenE HenvE g0 LAWS Hs96 stack_of.
  intros st m m' g a bs Hinv MU WM H1 H2 U. pose proof (pg_sepA st m g Hinv) as D.
  eapply u8arr_transport; [exact U| exact MU| exact WM|]. cbn [disjoint_from]. split; [|exact I].
  unfold GZ_STATE_SIZE in D. lia.
Qed.

(** The head cells of a handle with bytes in out, and the invariant after a step over [k] of them. *)
Lemma pg_head : forall st m g, pg_inv st m g -> x_have (g_x g) <> 0 ->
  exists nxt inp outp start skip how eof past rst pad0 pad1 po,
    b_ptr (g_out g) = Some po /\ nxt = addr po + x_next (g_x g) /\ 0 < addr po /\ addr po + 2 * g_size g < 2 ^ 63
    /\ 0 <= x_next (g_x g) /\ x_next (g_x g) + x_have (g_x g) = 2 * g_size g
    /\ zlen (b_data (g_out g)) = 2 * g_size g
    /\ rw_cells usegs m A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                             (g_size g) (g_want g) inp outp (g_direct g) how start eof past (g_level g) (g_strategy g)
                             rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1)
    /\ forall m' k, munch [(A, A + 136)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
         ugt_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ->
         rw_cells usegs m' A (gz_head (x_have (g_x g) - k) (nxt + k) (x_pos (g_x g) + k) (g_mode g) (g_fd g)
                                (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g) how start eof past
                                (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 (pg_upd g k) pad0) pad1) ->
         0 < k <= x_have (g_x g) -> x_pos (g_x g) + k <= POS_MAX -> pg_inv st m' (pg_upd g k).
Proof using Hsp63 Hlo0 HspE HlenE zri_frame zrd_frame LAWS Hs96 stack_of.
  intros st m g Hinv Hh.
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _ & Hhv & Hsize & Hwant & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & ?Hag).
  specialize (Hhv Hh).
  assert (HS : 0 < g_size g < 2 ^ 30) by (destruct Hsize as [E|E]; lia).
  assert (Hol : out_live g) by (split; [lia| left; exact Hm]).
  pose proof Hfields as (_ & Fout & Fnxt & _).
  destruct (Fout Hol) as (po & Eout & Eoutp).
  pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
  assert (Elo : zlen (b_data (g_out g)) = 2 * g_size g) by (rewrite (Ok23 Hol), Hm; reflexivity).
  assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
  { apply in_gzfp_owned. apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [lia| exact Eout]. }
  pose proof Hrng as Hrng'. rewrite Forall_forall in Hrng'. pose proof (Hrng' _ Hpo) as Rpo. cbn [fst snd] in Rpo.
  exists nxt, inp, outp, start, skip, how, eof, past, rst, pad0, pad1, po.
  split; [exact Eout|]. split; [rewrite Enxt, Eoutp; reflexivity|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [exact Hhv|]. split; [exact Elo|]. split; [exact Hhead|].
  intros m' k MU WM MI FR' GH' Hk Hp.
  assert (Hgf' : gzh st m' A (Some (pg_upd g k))).
  { eapply (pg_rel_hd st m m' g (pg_upd g k) A nxt (nxt + k) inp outp start skip ni no ti to how eof past past rst ao
              pad0 pad1 p1 p2);
      [exact Hfile| | exact HA'| exact HA63| exact Eain| exact Hzs| exact Hfields| exact Hmem| exact Hz| exact Hdisj|
       exact Hrng| exact MU| exact WM| exact GH'| | exact Eain| reflexivity| reflexivity| reflexivity| reflexivity|
       reflexivity| reflexivity| reflexivity| reflexivity| reflexivity].
    - apply pg_upd_ok; [exact Hgok| exact Her| exact Hm| exact Hk| exact Hp].
    - apply pg_upd_fields; [exact Hfields| exact Hm| exact Hk]. }
  exact (pg_inv_head st m m' g (pg_upd g k) Hinv MU WM MI FR' Hgf' (pg_upd_er g k Her Hm Hk) Hm
           (pg_rd_same g (pg_upd g k) st Hrok eq_refl eq_refl) eq_refl).
Qed.

Lemma pg_have_rng : forall st m g, pg_inv st m g -> x_have (g_x g) <> 0 -> 0 < x_have (g_x g) < 2 ^ 31.
Proof using.
  intros st m g Hinv Hh. pose proof Hinv as (_ & _ & _ & Hgf & _). destruct Hgf as [_ Hok].
  destruct (Hok g eq_refl) as [Hgok _]. destruct Hgok as [Ok1 _]. lia.
Qed.

(** memcpy returned (0x18fac) with the newline found or [left] bytes copied: the state updated, the exit. *)
Lemma pg_cpy_exit : forall (g : G) (st : St) (m2 : mem) (acc : list Z) (rest : list byte) (left nxt r : Z)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  left = len0 - 1 - zlen acc -> 0 < left -> pg_inv st m2 g -> g_seek g = 0 -> x_have (g_x g) <> 0 ->
  (forall p, b_ptr (g_out g) = Some p -> nxt = addr p + x_next (g_x g)) ->
  0 < nxt -> nxt + Z.min (x_have (g_x g)) left < 2 ^ 63 -> 0 < pg_n' g left <= Z.min (x_have (g_x g)) left ->
  zlen (pg_w g left) = Z.min (x_have (g_x g)) left ->
  (0 < r < 2 ^ 63 \/ (r = 0 /\ pg_n' g left = left)) ->
  u8arr usegs m2 Bf (gz_bytes (acc ++ firstn (Z.to_nat (pg_n' g left)) (pg_w g left))) ->
  Z.of_nat (length rest) = len0 - zlen acc ->
  u8arr usegs m2 (Bf + zlen acc + pg_n' g left) (skipn (Z.to_nat (pg_n' g left)) rest) ->
  x_pos (g_x g) + left <= gz_used g0 + len0 - 1 -> pg_from g -> frm0 fc ->
  implM usegs (pg_kl (pg_upd g (pg_n' g left), acc ++ firstn (Z.to_nat (pg_n' g left)) (pg_w g left), false)) st Q
    (MS (mkR (wz UPC_GGT_CPY) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             (wz (Bf + zlen acc)) (wz r) (wz (pg_n' g left)) (wz nxt) (wz left) (wz (-1))
             (wz (Z.min (x_have (g_x g)) left)) (wz (pg_n' g left)) s11 t3 t4 t5 t6)
        F (wz UPC_GGT_CPY) fc None m2 (seg_rom usegs)).
Proof using Hm0 HU HBfs Hlen0 HBf63 HBf HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE zri_frame zrd_frame LAWS Hs96 stack_of gret_mret.
  ltac2:(KReplay.run1z (kr_t_UPGets ()) [] "#=?Cp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p'4g001Np,3ptrp,2DSp,2ISO3S10p,2Stg02T5S11g02TXS12g00kUS13Q!s%1g00JSS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g01IVS1<Q11Q12Q16!s\%=O1pB1000S1>g002\S1?g0!s6$@O1Q1?Q1=O1S1AQ1@!s%';!s%Mg02U6Q12g01i6S1B!u/$!u#&CO1Q1;O2!t`'8O1O1g00Y`S1DQ1@fCg00A5S1EQ1Ep,4len0g00J5S1F!sk%2S1Gg00ARS1HQ1@fEO2O2O3g02UbS1Ig00K8S1JfDO2g02V>S1KfIfHfJO3Q!t1$g02WXS1L!wQ3fKO4Q1J!sq$XfS1M!sU+NiS1Ng00[GS1O!s]4LO4O1!s_$O1!sC%!s_$<!s2%O1g02Y?S1P!s6%g01nSS1Q!sm4NO4O2g00SfS1R!sD%f0O2S1S!u/'fIg01FPS1Tp,4addrf!vZ$2ZLS1UQ!th6OO4S1VO1O2O3!x_%i201ppB1120Q1IQ1JfHO2!s0$TfIg00@XS1WQ1NQ1VO1fJO2!vc$[ZS1XQ1F!x7/Y!s6$B!s%1!sB&ZO1S1[O1S1\O1S1]O1S1^O2S1_!uX$YES1`!tM%g02\7S1afPfKO2S1b!t>$]JS1cQ1bQ!tZ&!uP5PO4O1fK!xi$2!v<%Q!x}$g02]fS1dfQfL!sB%!si;Q!si$L!yR&_8S1eQ!te'fK!v4$fKQ1_!sl%`!wI&K!xW$!t@'afRfMO2fMO3!vI&_RS1fg02`]S1gfQp,2Bfg02akS1hg00L3S1iQ1@fPg00LPS1j!u&$0LoS1kQ1afSfNO2O1Q1d!s1&3O3O1O4!zJ+c:S1lg02cZS1mQ1=fP!sV%!|;'!u}%fQ!{|%Q1fQ1gfSQ1TQ1T!t\$!sG&R!uN%afUfPO2S1n!u5$d:S1oQ1=Q1kQ1nO1fQO3O4Q1cQ1Tg00Z:S1p!vk7V!vk$QO2Q1E!sQ$2dXS1q!sN3p,2g0O4S1r!t|&O2S1sQ!~9+!tR$elfW!{>$gGf@!s/$hPS1tQ1mQ1@fVO2S1uO1!tb$JQ1lQ1uO1O2Q!sH&=!sH%v!sH0vO1!t%$i5S1w!x~:[O4O1S1xfVO2Q!xz,!s6&!x^%W!s6&S1yQ1xO3!y0&cfVQ1x!sM,yfV!y#%!z<=\!vO$WO2S1z!xG%iWg02jHQ1:p,2spO2S1{!v8$7O1S1|O2S1}!uI'{O2!s1'|!s1'g02k2Q1{!s9$O2!~N%!#85&~g02kRS20Q1YQ!}B$21!{Q%Q1YO2S2!sv+^!~n&J!{a$!sf&2!#3E%S24!sN'!s\$5g00V6S26g02l:S27!t,%f1O3pB0000i212HapB0121S28Q25Q26!si'_!tt-!sF$9Q!to&FQ1\O1S2:O2S2;Q!tl+2:!tl,XQ1Y!s7$S2<!tw,=!s/'>!t:&!tb%2:!tb,!t\'?!t\0!sk,!t\'@f1g00nPS2Ag02l^g02mD!ur'O2Q22eS2BO1S2CQ2=f4Q!s3%DQ23!~3%d6S2Eg00_7S2F!#<F$2FO1g00e4S2GQ1@f1O2S2Hg00f0S2IQ1!{V$0fNS2Jg00g2S2K!s;'g]S2Lg00h<S2MQ2Mg00h\S2Ng00i<S2OQ!sQ&Q2LQ!sG$Q!sB%`S2P!yx%meS2Q!z_$JO2S2Rg02nHS2Sg00jKS2T!sA$4O2S2UO4g00l:S2VO7S2Wg00lZS2XQ2MO1Q2WO8g00m<!tA,NO2S2Yg00m^f0f2Q2Ag00E:S2Zg00njS2[!|+%!s6$oJf0f!v`$[O3dg0106!td%f1O3O4S2\i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!xH$5!sr$cQ1Jf0!|&'!w-%]!xN-5f0!~x$mQ1@fbO2O1f;O2i267__arith!t$$6i278__sat101!s8$7i287!s8$99!s7$8i29!s7&8!s7$!s=+:!s`'0!s8$:!sf';!s>'2!s8$;i2<3z97!s3$<i2=3H!s3&=i2>5cstr!sg%>i2?4cstr!s4$?!|T'H!#5l%O2S2^eQ2^f?Q1KfYfXfZO3Q1`p,3envp,1cfZfYg02noS2_!#7A47dblocksp,7i!s0%Q1RQ10f[O2S2`O6g030AS2aQ1:Q1TQ1{g00UXS2b!#Ey1!#>I,2cO1S2dO1!s4%eO!wO$fO2S2gp,2tpp,2loO7!tu$5framep,1cp,2sEfZp,2mEfYp,2spg00^WS2hg005dS2i!#En$O2S2jg00HFS2k!s9%!#;'%!#;3$!#9]+2lO4Q2EQ2jO1S2mO3S2n!tF$g030gS2o!t6&p,2rap,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10O>!sw%29S2pQ1gp,2St!w054addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!we5fZfYp,1AQ2`OB!tG%3IS2!#<d3Q2`O4!#@Q'g034`S2r!#;G6g035nS2s!yN$g037=S2t!u;:6rd_eofQ2`fZO7p,6client!y~%!vi'!wH,5!#C2$!s$%g038TS2u!t%$Q1gQ2iQ1<Q10O1S2v!s1$?Q1@!yK%wO2S2xg039bS2yQ2k!sT$0!sI+2S2zQ2ZQ2k!s<-g03;5S2{f\Q1af\fWO2S2|O2Q!#B]$YQ1j!yE$kQ2|!#BM$!sJ$O3O3O4g01]:S2}O4O1f[g03<I!x;4Cl!|f'!zu%Q2x!yQ+pp,2gp!{F'!y`X!s+$1!{r+!{p$!|:$Q2nQ2mQ2xQ!}zIg008bS2~Q2vQ2wf0O3O6i2@1rpB012@!u,%StQ1>Q1;!y;$<Q10p-0Q!sZ+3O3S30Q!{8~!{8+3f2!{8%!tJ'4O3OBQ26i2A1xi2B2g1n10112A00021012B00!zk%=]!{_41RQ10!#EK$2Q30!zJ'6!sW%?1!sW430!|8%!{\D30f2O7!vN'!z2%p-0g03@DS31!vX,!}-';f1Q2a!#Cd$BfO2S32O3g03@aQ1gf2!#4d%h!z^&0Q2h!#;Z$Q2E!{M%!#J#%!#E<%;f0!su%Q1JO2O3i2C2bs!v92C00g03AoQ1gf1!}D04!}B,i2D3a0'!x}$Di2E2m!s2%Ei2F2s!s2%F!yC%OOS33g03CGS34g03DRS35!tU%g03E]O2S36Q2g!{e,fTfSfRQ32!ur'!#75&37fQfPfOfNfMfLfKfJ!sH'1AO2S38!uT'!#K{/Y!u%%!sB%fU!s0'Q2|O2S39!s>&V!sH+W!sH,b!#V<&3:!t%'zO2Q3!|~%1fIfHfGfFOOfEQ36fDQ2XQ1;O1S3;fZg03G1S3<Q1gO1O7O7f0!#<D,\f[Q!#<?O]O2O!vF&!#;H@]!#;H$\p,2spQ!#:O%Q2o!s8&!#:Jd!~3~!~3,]f\!~3$!us%^O2S3=OB!tL$!#:J43=!#:J,Q!#:E5^O4Q!#:@%!}]F=f]!#:;2]p!#:;@!wP8^!wP%]!wP4]!wP~!wPt^f]!wP-_O2S3>!wP=>!wPB_!wPP>f^!wP3^!wP@Q!#>^-xQ!#>9%!#>%4Q2{f`Q1af`f[O2S3?!#=|']!#=|+3?!#=|$!sJ$!#=|$Q!#=w%_Q33Q34Q35Q!#4l2XfWfVQ32Q37fU!#4z$!#4e&Q!#4Q9]!#4Q/Y!#4/'3?O2S3@!s>&Z!sH+[O2Q!#4A+!#V,:`!#?q$!t$$3@!#4a%!#67%OOfIQ36fHQ3;f^Q!#4T1!{/3`!{/%_!{/4`!{/~!{/taf`!{/-bO2S3A!{/=A!{/Bb!{/PAfa!{/3a!{/A!w#%a!w#~!w#tbfa!w#-cO2S3B!w#=B!w#Bc!w#PBfb!w#3b!w#>!#3-NdQ1afd!#5P$C!#3-'a!#3-,C!#3-$!sJ$!#3-0c!#3-<\f[fZ!#3-%Y!#3<$!#36&!#3-:a!#3-/]!#3-+CO2S3D!s>&^!sH+_!#3-Gd!#5$$!#3-$D!#3-%!#4`%OOfMQ36fLQ3;fb!#3-0Q2ofc!z^~!z^tefd!z^-fO2S3E!z^=E!z^Bf!z^PEfe!z^3e!z^?!v1~!v1/ffe!v1-gO2S3F!v1=F!v1Bg!v1PFff!v13f!v1<!}gOhQ1afh!#4/$G!}g+e!}g-G!}g%!sJ$!}g1g!}g=`f_f^!}g&]!}u%!}o'!}g;e!}g0a!}g,GO2S3H!s>&b!sH+c!}gHh!#3a$!}g%H!}g&!#3A%OOfQQ36fPQ3;ff!}g3!yh~!yh'hfg!yh-iO2!ye<!sH%jO2S3I!yoBj!yoPIfi!yo3i!yo=!tk?kO2S3J!tkBk!tkPJfj!tk3j!tk:!{ZOlQ1afl!}x%K!{Z+i!{Z-K!{Z%!sJ$!{Z1k!{Z=dfcfb!{Z&a!{h%!{b'!{Z;i!{Z0e!{Z,KO2S3L!s>&f!sH+g!{ZHl!}T%!{Z%L!{Z&!}4&OOfUQ36fTQ3;fj!{Z3!xJ;mO2!xGBn!xGO!s{%nO2fm!xN3m!xN;!tK?o!tKUoO2fn!tK3n!tK8!yqOpQ1afp!{r%M!yq+m!yq-M!yq%!sJ$!yq1o!yq=hfgff!yq&e!z#%!yy'!yq;m!yq0i!yq,MO2S3N!s>&j!sH+k!yqHp!{k%!yq%N!yq&!{K&OOfYQ36fXQ3;fn!yq2!x&<q!x&UrO2fq!x&3q!x&9!s|MsO2fr!s|3r!s|6!x~OtQ1aftfoO2S3O!x~+q!x~-O!x~%!sJ$!x~1s!x~=lfkfj!x~&i!y4%!y-'!x~;q!x~0m!x~,OO2S3P!s>&n!sH+o!x~Ht!zx%!x~%P!x~&!zX&OOf]Q36f\Q3;fr!#3q2!w[IuO2ft!w[3u!w[6g03HFfvfufwf\O4!#hO$I`S3QQ1g!sX$loQ2fO4g03JkS3R!s=$!#3`&!sL%v!sL,Q!sG%v!~\QyQ1afyftO2S3S!x\+v!x\-S!x\%!sJ$!x\1x!x\=qfpfo!x\&nfm!xl%!xf%!x\;v!x\0r!x\,SO2S3T!s>&s!sH+t!x\Hy!tx$t!x\%T!x\&!z8&OOfbQ36faQ3;fw!x\2!v~%x!v~4yO2g03L8f{fzf|faf_!x8$MSS3U!vQ$@Q!s/oAQ1A!s//!uW'3ptr!#9W&!$>U'Q!$>P&Q!$>K4p+01IO4S3VO2Q!$>?$!$9w&;Q!$>=+0O1Q!$>87!sf+WO1S3X!$8X$!$:z%!sc-O2S3Y!s?'!s|/g01LTS3ZQ1Yg01ATS3[!t1<\O2S3]O2Q1_!#<5%cQ1JQ3X!#<C-1TQ3XQ1NQ!t`%^O2Q3]!uM-!$=S&1=jS3!#kQ%Q3V!xx%]!#zm&MmS3`Q1gp+01Gp,1Ag03O<S3aQ3^f;Q1p!t,$!#8T5!t{&g00?LS3b!sE:!uw&Q2~!w_'!#z&'PJS3c!s]:O3O1Q3\g01KFS3d!sL:f:f9g01Z\S3e!sI;6f8f5f4g03QXS3f!u<<3RgS3g!sl;3f7Q!$F\4!sc+14;S3h!t&=T9S3i!sE4!#KZ%!sL$5g03UHS3j!sk8f2O5f1OHO4Q1>!$$>$VVS3kQ2hQ2jQ!$'m+1A!z3$1A!$E0&!$,R'6O1S3lO1S3m!$,P$O2O4Q2mO3S3n!t3%1O3g03WcS3o!y#&Jf2O3!~V&3O2S3pQ2of4p!#XceS3qQ!z7$f5!t~$3aQ1E!#4r8p+01OO4S3rO1S3sf4O2Q1TfAf4O2S3tQ1T!ze$!sD$u!sD$!zl9!sj$vQ!zj9!sC$w!zm;Q!zh9O!zh%S3xQ!~+9!s|$yQ!{$9!sC$zf@f?Q!z~9!sG${f<f>f;f:Q!z|9!sK$|Q!zz9!sC$}f9f=!z}:!sG$~Q!z{9OO4S40Q!zy@OO5S41Q!zw5Q2{!sF$f4O2f8O5f7!z~%!$J,&5O2S42Q1cf5!xe=PO4S43O1S44!#>6$c!x\&!sU9QO4S45O1f6O2g03Y0S46O2Q1K!sC$f8!tb&Rf7!$N}+!s+Gi2G1kpB112G!s+$!$R~$!s$-i2H2popB012HO2i2I4pad!$<&$IO2i2J4pad!$A\$JO2i2K3rst!s5$KO2i2L4pa!s6&LO2i2M3eof!s5$MO2i2N3how!s5$NO2i2O4skip!s6$OO2i2P5star!se%PO2i2Q4out!sG%QO2i2R3in!s5%RO2i2S3nx!sT%SO2Q!#=L~!#=LhJO4S47!#=L\!sf$8O1S49!#=L&!#=98Q3ZQ1Y!~%:!sl$:O2S4;!#=/349!#=/149Q1NQ!tC%<O2Q4;!#=/3Q!#=&'47!{B$!sJ'!#<}'H!#5o&4<!#<x$48!#<x;JO4!#5/9J!#<s<!#5+9J!#<n%4:!#4g9J!#<i$!#4d9J!#<d+!#4a9!t{$g!sb;!#<Z<!s^$h!s@<!#4U>JO5Q!#<K8J!#<K2Q3kQ!#;Y$Jf1O3Q!#;T'K!#;T$pQ!#:Y744f4O2Q!#:-'!#4e$=!#:-=PO4S4>!w}:!sC$?!x$RP!#:-%4@!{':!s|$A!xE:!sC$B!#:-=!sG$C!#:-A!sK$D!xN:!sC$E!#:-=!sG$F!xT:!sC$G!xWAPO5S4H!#:-<P!#:-4!#9|,45!$Y%$!#9_BRO4S4IO1S4Jf6O2Q!#9],R!#9]'S!#9]R!#9X>!#9R&!#9J&!#9B&!#9;&!#93&!#9+&!#8}&!#8u&!#8l&!#8d&!#8]&!#8V$!#S8N~Q1af~fyO2S4!#ea+{!#S8+4!#ea%!sJ$!#S80}!#S8<vfuft!#S8%sfr!#SH$!#SB$!#S8:{O!#S8-w!#S8'4KO2S4!#ea&x!sH+y!#S8G~!tx$y!#7:$!#ea&!#Tl%OOfgQ36ffQ3;f|!#^n2!#<2~!#<2aLO4S4M!#<2\!sf$NO1S4O!#<2]!sl$PO2S4Q!#<24O!#<22O!}H$!tC$RO2Q4Q!#<2>M!wv%Q!#<21J!#<2'R!#<2%N!#<2;L!#<2;L!#<2SL!#<2&P!#6k9L!#<2?L!#<2CL!#<2;L!#<2?L!#<2;L!#<2BL!#<2;L!#<2<L!#<20M!#<2?1NQ!#6T$S!#<:,4J!#<2=RO4S4T!w}:!sC$U!x$RR!#<2&V!{':!s|$W!xE:!sC$X!#<2=!sG$Y!#<2A!sK$Z!xN:!sC$[!#<2=!sG$\!xT:!sC$]!xWARO5S4^!#<2<R!#<2?!#3G8SO4S4_O1S4`!#<OFTO4S4a!#O0$!#<L-T!#<L'U!#<L~!#<Lj!#8_~!#8_`MO4S4b!#8_3<!#8_J!sf$cO1S4d!#8_]!sl$eO2S4f!#8_4d!#8_2dQ1NQ!tC%gO2Q4f!#8_>b!#8_$f!#8_1K!#8_'gf<Q1p!sv$!#3c9M!#8_;M!#8_SM!#8_&e!#3@9M!#8_?M!#8_CM!#8_;M!#8_?M!#8_;M!#8_BM!#8_;M!#8_<M!#8_0N!#Mk@`!#`|&B!s/&!wy$_O1S4h!#8e=SO4S4i!x':!sC$j!x-RS!#8e&k!{1:!s|$l!xK:!sC$m!#8e=!sG$n!#8eA!sK$o!xT:!sC$p!#8e=!sG$q!xZ:!sC$r!x]ASO5S4s!#8e<S!#Mq@a!#MqHUO4S4tO1S4u!#8K2U!#8K'V!#8K~!#8Kh!#MiMp+01CQ1a!s-$f}O2S4v!#Mo&p+01@!#Mr,vO1Q1d!sP+!#Mu/p+01B!#Mx<zfyfx!#Mx%w!#N-$!#N$&!#Mx9!tK$O!#M{-{!#M{+vO2S4w!s>&|!sH+}!#M{F!u6$!#Ox$!#7M$w!#M~%!#OX%OOfkQ36fjQ3;p+01A!#N%w!#<?oOO4S4x!#<?3>!#<?43rO1S4y!#;}HyO2S4z!#;c4y!#;c2yQ3sO2Q4z!#;[>x!w4%z!#;[1M!#6q&3sf>Q3uQ3vQ3wQ3xQ3yQ3z!#:6${!#9w+|Q3}f3f7Q3~Q40Q!#ln7!v2$!#8U<O!#8U0P!#J6C!~q${!#8]&D!#8]&4!#rP>UO4S4|!#8U9!sC$}!#8UQU!#8U&~!#8U9UO4S50!#8U9!sC$1!#8U=!sG$2!#8UA!sK$3!#8U9!sC$4!#8U=!sG$5!#8U9!sC$6!#8U@UO5S57!#8U<U!#J<UVO4S58O1S59!#8rFWO4S5:!#J<4W!#8o'X!#8o~!#8ob!#4j~!#4jWPO4S5;!#4j3?!#4j443O1S5<!#4jG4AO2S5=!#4j35<!#4j15<Q44O2Q5=!#4j=5;!y0$!sJ'!#4j'N!#IG'4f?Q4=Q4>Q4?Q4@Q4AQ4Bf;f9Q4C!#4j'4DQ4Ef3f7Q4FQ4GQ!#gR7p!#4@%!#4j9P!#4j0Q!#4j?59!#4b&E!#FA,!{S%>!#4j=!{y$?!#4j9!sC$@!#4jQV!#4j%5A!#4j9!s|$B!#4j9!sC$CfA!#4j;!sG$D!#4jA!sK$E!#4j9!sC$F!#4j=!sG$G!#4j9!sC$H!#4j@VO5S5I!#4j<V!#4j?5:O1S5J!#4PFXO4S5KO1S5L!#4S2X!#4S'Y!#4S~!#4S`!#F<QG!#F<%Gp+01BO2S5!$Lx'p+01D!#F?+5M!#F?'!sS'!#FB3F!#FB<~f}f|!#FB%{!#FP$!#FJ&!#FB=DO!#FB,p!#FS$!sR&5MO2S5N!sA,A!sN/B!#FKJG!#HN'!#4T$!$M>&!#H-%OOfoQ36fn!#FN%E!#FNn!#8YoRO4S5O!#8Y3A!#8Y5IO1S5P!#8YHWO2S5!#lc45P!#8Y2PQ4SO2Q5!#l[>5O!w'%!#l[2P!#8Y'SfAQ4JQ4TQ4UQ4VQ4WQ4Xf=f9Q4Y!#8Y+ZQ4[!#8Y$\Q4]Q!#cy7!v2$!#8Y<R!#8Y0S!#FEB!~r%R!#8a&G!#8a&5L!#8Y=XO4S5S!#8Y9!sC$T!#8YQX!#8Y&U!#8Y9!s|$V!#8Y9!sC$WfC!#8Y;!sG$X!#8YA!sK$Y!#8Y9!sC$Z!#8Y=!sG$[!#8Y9!sC$\!#8Y@XO5S5]!#8Y<X!#FEUYO4S5^O1S5_!#8sFZO4S5`!#FE4Z!#8p'[!#8p~!#8pZ!#4Y~!#4YNSO4S5a!#4Y3B!#4Y5_O1S5b!#4YHlO2S5c!#4Y4b!#4Y2bQ4`O2Q5c!#4Y>a!#4Y$c!#4Y1Q!#4Y'`fBQ4hQ4iQ4jQ4kQ4lQ4mf>f:Q4n!#4Y+oQ4p!#4Y$qQ4rQ!#_m7p!#4/%!#4Y9S!#4Y0T!#F4@_!#4Q&H!#F4-!{B$d!#4Y=!{h$e!#4Y9!sC$f!#4YQY!#4Y&g!#4Y9!s|$h!#4Y9!sC$ifDf@!#4Y9!sG$j!#4YA!sK$k!#4Y9!sC$l!#4Y=!sG$m!#4Y9!sC$n!#4Y@YO5S5o!#4Y<Y!#F4@`!#eOH[O4S5pO1S5q!#4?2[!#4?'\!#4?~!#4?X!#F%QK!#F%%!uO$FO2S5rO!#F%,H!#F%,r!#F%'!sS'!#F%3J!#F%;p+01Cp+01Bp!#cG$2Q37p+01@!#FC$!#F=&!#F5=HO!#F51D!#F5+rO2S5s!sA,E!sN/F!#F5JK!#HA'!#4U$s!#F5%!#Gy%OOfsQ36fr!#F5%I!#F5e!#8QoUO4S5t!#8Q3D!#8Q5tO1S5u!#8QG50O2S5v!#8Q4u!#8Q2uQ4{O2Q5v!#8Q>!$dk$!sJ'!#8Q'S!#8Q'{fDQ4uQ4|Q4}Q4~Q50Q51f@f<Q52!#8Q'53Q5!#wn$55Q56Q!#_i7!v2$!#8Q<U!#8Q0V!#F+C!~m$w!#8Y&J!#F+'q!#8Q=[O4S5x!#8Q9!sC$y!#8QQ[!#8Q&z!#8Q9!s|${!#8Q9!sC$|fFfB!#8Q9!sG$}!#8QA!sK$~!#8Q9[O4S60!#8Q=!sG$1!#8Q9!sC$2!#8Q@[O5S63!#8Q<[!#F+U\O4S64O1S65!#8nF]O4S66!#F+4]!#8k'^!#8k~!#8kR!#4H~!#4HEVO4S6!$Vs4E!#4H458O1S68!#4HHBO2S69!#4H368!#4H168Q59O2Q69!#4H=6!$V7$!sJ'!#4H'T!~d'59fEQ5>Q5?Q5@Q5AQ5BQ5CfAf=Q5Df6f9!#4H$EQ5F!#4H$GQ5HQ!#_G7p!#3v%!#4H9V!#4H0W!#4H?65!#4@&K!#Es,!{1%:!#4H=!{W$;!#4H9!sC$<!#4HQ\!#4H%6=!#4H9!s|$>!#4H9!sC$?fGfC!#4H9!sG$@f<f?!#4H=!sK$A!#4H9!sC$B!#4H=!sG$C!#4H9!sC$D!#4H@\O5S6E!#4H<\!#4H?66!#EsH^O4S6FO1S6G!#4-2^!#4-'_!#4-~!#4-P!#EkQO!#Ek%Op+01JO2S6HO!#Ek,L!#Ek+6H!#Ek'!sS'!#Ek3N!#Ek?Gp+01Fp!#bd$!#Ek&Dp!#F,0p!#F#+!#Ew=LO!#Ew1H!#Ew'6HO2S6I!sA,I!sN/J!#Ew13s!uB'2Q6I!#E[%!#GG%OOfwQ36fv!#E[%M!#E[\!#80oXO4S6J!#803G!#805KO1S6K!#80HVO2S6L!#804K!#802KQ5RO2Q6L!#80>!vq&L!#801V!#80'RfGQ5LQ5SQ5TQ5UQ5VQ!#`i%5Xf6f;!#80$YQ5Z!#80$[Q5\Q!#^v7!v2$!#80<X!#800Y!#ERB!~L%M!#88&!s/'Q6G!#80=^O4S6N!#809!sC$O!#80Q^!#80&P!#809!s|$Q!#809!sC$RfIfE!#809!sG$Sf<fA!#80=!sK$T!#809!sC$U!#80=!sG$V!#809!sC$W!#80@^O5S6X!#80<^!#ERU_O4S6YO1S6Z!#8MF`O4S6[!#ER4`!#8J'a!#8J~!#8JJ!#47~!#47<YO4S6\!#473H!#475^O1S6]!#47HhO2S6^!#474]!#472]Q5_O2Q6^!#47>\!#47$^!#471W!#47'_fHQ5dQ5eQ5fQ5gQ5hQ!#`G%5jf6f<!#47$kQ5lf3f8Q5mQ5nQ!#^T7p!#3e%!#479Y!#470Z!#EA@Z!#4/&N!#EA-!zx$_!#47=!{F$`!#479!sC$a!#47Q_!#47&b!#479!s|$c!#479!sC$dfJfF!#479!sG$ef<fB!#47=!sK$f!#479!sC$gf9f>!#479!sG$h!#479!sC$i!#47@_O5S6j!#47<_!#EA@[!#EAHaO4S6kO1S6l!#3u2a!#3u'b!#3u~!#3uH!#E9QS!#E9%!uZ$NO2S6mO!#E9,P!#E9,m!#E9'!sS'!#E93R!#E9?!vK$Jp!#ah$!#E9&Hp!#ES0p!#EM5!#EB=PO!#EB1L!#EB+mO2S6n!sA,M!sN/N!#EB14`!s<&O2Q6n!#EB$p!#Fm+OOf{Q36fz!#EE%Q!#EES!#8'o[O4S6o!#8'3J!#8'5pO1S6p!#8'H{O2S6q!#8'4p!#8'2pQ5wO2Q6q!#8'>!%O3$!sJ'!#8''Y!#8''wfJQ5qQ5xQ5yQ5zQ5{Q!#_y%5}f6f>!#8'$~Q60f3f:Q61Q62Q!#^-7!v2$!#8'<[!#8'0\!#E<C!~G$r!#83&P!#E<'l!#8'=aO4S6s!#8'9!sC$t!#8'Qa!#8'&u!#8'9!s|$v!#8'9!sC$wfLfH!#8'9!sG$xf<fD!#8'=!sK$y!#8'9!sC$zf9f@!#8'9!sG${!#8'9!sC$|!#8'@aO5S6}!#8'<a!#E<UbO4S6~O1S70!#8HFcO4S71!#E<4c!#8E'd!#8E~!#8EB!#3~~!#3~3\O4S72!#3~3K!#3~464O1S73!#3~G6>O2S74!#3~373!#3~173Q65O2Q74!#3~=7!#8`$!sJ'!#3~'Z!~B'65fKQ6:Q6;Q6<Q6=Q6>Q!#_W%6@f7f?f5f4Q6AQ6Bf3f;Q6CQ6DQ!#]d7p!#3T%!#3~9\!#3~0]!#3~?70!#3v&Q!#E'-!zg$5!#3~=bO4S76!#3~9!sC$7!#3~Qb!#3~%78!#3~9!s|$9!#3~9!sC$:fMfI!#3~9!sG$;f=fE!#3~=!sK$<!#3~9!sC$=f9fA!#3~9!sG$>!#3~9!sC$?!#3~@bO5S7@!#3~<b!#3~?71O1S7A!#3dFdO4S7BO1S7C!#3g2d!#3g'e!#3g~!#3g@!#D~QW!#D~%Wp+01RO2S7DO!#D~,T!#D~+7D!#D~'!sS'!#D~3V!#D~?Op+01Np!#a3$!#D~&Lp!#E@0p!#E:5!#D~=TO!#D~1P!#D~'7DO2S7E!sA,Q!sN/R!#D~15J!s<&O2Q7E!#D~+!#FZ2O!u<$@Q36f~!#E2%U!#E2J!#8%o^O4S7F!#8%3M!#8%5FO1S7G!#8%HQO2S7H!#8%4G!#8%2GQ6MO2Q7H!#8%>!$,g$!sJ'!#8%'\!#8%'MfMQ6GQ6NQ6OQ6PQ6QQ!#_P%6Sf9fA!#8%$TQ6Uf3f=Q6VQ6WQ!#]]7!v2$!#8%<^!#8%0_!#E%B!~B%I!#81&S!#81&7C!#8%=!~{$J!#8%9!sC$K!#8%Qd!#8%&L!#8%9!s|$M!#8%9!sC$NfOfK!#8%9!sG$Of?fG!#8%=!sK$P!#8%9!sC$Qf9fC!#8%9!sG$R!#8%9!sC$S!#8%@dO5S7T!#8%<d!#E%UeO4S7UO1S7V!#8CFfO4S7W!#E%4f!#8@'g!#8@~!#8@:!#3m~!#3m&_O4S7X!#3m3N!#3m5YO1S7Y!#3mHcO2S7Z!#3m4Y!#3m2YQ6ZO2Q7Z!#3m>X!#3m$Z!#3m1]!#3m'ZfNQ6_Q6`Q6aQ6bQ6cQ!#_-%6ef:fBf6f4Q6fQ6gf3f>Q6hQ6iQ!#];7p!#3C%!#3m9_!#3m0`!#Dp@V!#3e&T!#Dp,!zV%[!#3m=!z|$\!#3m9!sC$]!#3mQe!#3m&^!#3m9!s|$_!#3m9!sC$`fPfL!#3m9!sG$af@fHf<!#3m;!sK$b!#3m9!sC$cf9fD!#3m9!sG$d!#3m9!sC$e!#3m@eO5S7f!#3m<e!#Dp@W!#buHgO4S7gO1S7h!#3S2g!#3S'h!#3S~!#3S8!#DeQ[!#De%[p+01VO2S7iO!#De,X!#De,i!#De'!sS'!#De3Z!#De?!vV$Rp!#`S$!#De&Pp!#E#0p!#Dy5!#De=XO!#De1T!#De+iO2S7j!sA,U!sN/V!#De2w!s<&O2Q7j!#De+!#FA2!#De$DQ36p+01C!#Dh%Y!#DhA!#7poaO4S7k!#7p3P!#7p5kO1S7l!#7pHvO2S7m!#7p4l!#7p2lQ6rO2Q7m!#7p>!&8o$!sJ'!#7p'_!#7p'rfPQ6lQ6sQ6tQ6uQ6vQ!#^s%!#^Y%8f4Q6yQ6zf3f@Q6{Q6|Q!#]$7!v2$!#7p<a!#7p0b!#D_C!~4$n!#7x&!#8%&Q7!%?H>!~m$o!#7p9!sC$p!#7pQg!#7p&q!#7p9!s|$r!#7p9!sC$sfRfN!#7p9!sG$tfBfJf>!#7p;!sK$u!#7p9!sC$vf9fF!#7p9!sG$w!#7p9!sC$x!#7p@gO5S7y!#7p<g!#D_UhO4S7zO1S7{!#85FiO4S7|!#D_4i!#82'j!#82~!#822!#3\}bO4S7}!#3\3Q!#3\5~O1S7~!#3\G79O2S80!#3\4~!#3\2~Q70O2Q80!#3\>!%>]$!sJ'!#3\'`!}x'70fQQ75Q76Q77Q78Q79Q!#^Q%!#^7%9f5Q7<Q7=f3fAQ7>Q7?Q!#\^7p!#32%!#3\9b!#3\0c!#DN@!%:G'W!#DN-zO1S81!#3\=hO4S82!#3\9!sC$3!#3\Qh!#3\%84!#3\9!s|$5!#3\9!sC$6fSfO!#3\9!sG$7fCfKf?f;!#3\9!sK$8!#3\9!sC$9f9fG!#3\9!sG$:!#3\9!sC$;!#3\@hO5S8<!#3\<h!#DN@|!#DNHjO4S8=O1S8>!#3B2j!#3B'k!#3B~!#3B0!#DFQ_!#DF%_p+01ZO2S8!&xB'p+01\!#DF+8?!#DF'!sS'!#DF3^!#DF?Wp+01Vp!#_g$!#DF&Tp!#D`0p!#DZ5!#DF=\O!#DF1X!#DF'8?O2S8@!sA,Y!sN/Z!#DF16Z!s<&O2Q8@!#DF+!#Ez2!#DF$H!#DF%G!#DF%]!#DF8!#7_odO4S8A!#7_3S!#7_47BO1S8B!#7_HMO2S8C!#7_38B!#7_18BQ7IO2Q8C!#7_=8!#kY$!sJ'!#7_'b!#7_'IfSQ7CQ7JQ7KQ7LQ7MQ!#^/%!#]m'7Q7PQ7Qf3fCQ7RQ7SQ!#\<7!v2$!#7_<d!#7_0e!#D=B!}{%!%K#&fY!#7g&8!%=D>!~\$E!#7_9!sC$F!#7_Qj!#7_&G!#7_9!s|$H!#7_9!sC$IfUfQ!#7_9!sG$JfEfMfAf=!#7_9!sK$K!#7_9!sC$Lf9fI!#7_9!sG$M!#7_9!sC$N!#7_@jO5S8O!#7_<j!#D=UkO4S8PO1S8Q!#7|FlO4S8R!#D=4l!#7y'm!#7y~!#7y&!#3KteO4S8S!#3K3T!#3K5UO1S8T!#3KH_O2S8U!#3K4T!#3K2TQ7VO2Q8U!#3K>S!#3K$U!#3K1c!#3K'VfTQ7[Q7\Q7]Q7^Q7_Q!#]e%!#]K'8Q7bQ7cf4fDQ7dQ7eQ!#[r7p!~y&!#3K9e!#3K0f!#3K?8!$#=&fZ!#D+,!z4%V!#3K=!zZ$W!#3K9!sC$X!#3KQk!#3K&!%q7:!s|$Z!#3K9!sC$[fVfR!#3K9!sG$\fFfNfBf>!#3K9!sK$]!#3K9!sC$^f:fJ!#3K9!sG$_!#3K9!sC$`!#3K@kO5S8a!#3K<k!#3K?8R!#D+HmO4S8bO1S8c!#312m!#31'n!#31~!#31$!#C|Qc!#C|%cp+01^O2S8dO!#C|,`!#C|,d!#C|'!sS'!#C|3b!#C|?[p+01Zp!#^{$!#C|&Xp!#D>0p!#D85!#C|=`O!#C|1\!#C|+dO2S8e!sA,]!sN/^!#C|17A!s<&O2Q8e!#C|+!#EX2!#C|$L!#C|%K!#C|%a!#C|2!#7NlgO4S8f!#7N3V!#7N5gO1S8g!#7NHrO2S8h!#7N4g!#7N2gQ7nO2Q8h!#7N>f!vV%h!#7N1e!#7N'nfVQ7hQ7oQ7pQ7qQ7rQ!#]C%!#]%,7uQ7vf6fFQ7wQ7xQ!#[P7!v2$!#7N<g!#7N0h!#CsC!}j$i!#7V&\!#Cs'c!#7N=!~K$j!#7N9!sC$k!#7NQm!#7N&l!#7N9!s|$m!#7N9!sC$nfXfT!#7N9!sG$ofHfP!%;P$f!sK<p!#7N9!sC$qf<fL!#7N9!sG$r!#7N9!sC$s!#7N@mO5S8t!#7N<m!#CsUnO4S8uO1S8v!#7kFoO4S8w!#Cs4o!#7h&20!#7h~!#3:khO4S8!%t94W!#3:5zO1S8!%t9H85O2S8!%t948!%t928yQ7{O2Q8!%t9>8!%t9$8!%t92f!#3:'{fWQ81Q82Q83Q84Q85Q!#\y%!#\_,88Q89f7fGQ8:Q8;Q!#[-7!v2$f3!#3::h!#3:0i!#Cb@v!#32&]!#Cb-!y{${!#3:=!zI$!%t9:!sC$!%t9Rn!#3:&!%t9:nO4S9!%t9:!sC$1fYfU!#3:9!sG$2fIfQfEfA!#3:9!sK$!%t9:!sC$4f=fM!#3:9!sG$!%t9:!sC$!%t9AnO5S9!%t9=nf4O2f9!#Cb:wO1S98!~xF20O4S99O1S9:!~{220!~{+1!~{}!#C]Qg!#C]%!#Yi$O2S9;O!#C],d!#C]+9;!#C]'!sS'!#C]3f!#C]?_p+01^p!#^:$!#C]&\p!#Cw0p!#Cq5!#C]=dO!#C]1`!#C]'9;O2S9<!sA,a!sN/b!#C]2!#l%$!ss$9<!#C]+!#E92!#C]$P!#C]%O!#C]%e!#C]6!y5'3!#7@VjO4S9=!#7@3Y!#7@48=O1S9>!#7@HHO2S9?!#7@39>!#7@19>Q8DO2Q9?!#7@=9=!vM%?!#7@1h!#5\&8DfYQ8>Q8EQ8FQ8GQ8HQ!#\Z%!#\@,8KQ!#[d%8MQ8NQ!#Zg7!v2$f5!#7@:j!#7@0k!#CTB99O1!#7E&!%Wg&Q9!%8a=20!&C%:20!&C%R20!#77$!#748!t8%d!s@:f[fW!#7-8!sD$KfS!%8t$f!t$<g!sb;?fO!#6}8!s^%h!s@<!#6w=20!&C@7!#A['4O2f;!#C0N21O4S9@O1S9!$T:F22O4S9BO1S9!$T:222!#76'3!#76v!~`ckO4S9D!~`4Z!~`6PO1S9E!~`IZO2S9F!~`5E!~`3EQ8QO2Q9F!~`?D!~`%F!~`2i!~`+QfZQ8VQ8WQ8XQ8YQ8ZQ!#[o%!#[U,8]Q!#Zy%8_Q8`Q!#Y|7!~6%6O5f2!~`7k!~`1l!~`@9A!~['`!#Bz,!ym%!%3<=!z;%H!~f:!sC$I!~iR1!#Bz%9J!~l:!s|$K!~o:!sC$Lf\fX!~r:!sG$MfLfTfHfD!~u:!sK$N!~x:!sC$Of@fP!~{:!sG$P!~~:!sC$Q!#3%@1O5S9R!#3+<1f4O2f<O5f8!#3+5!~;%S!~jG3O4S9TO1S9U!~j33!~j+4!~ju!#BrQk!#Br%kp+01fO2S9VO!#Br,h!#Br,V!#Br'!sS'!#Br3j!#Br?cp+01bp!#]0$!#Br&`p!#C40p!#C-5!#Br=hO!#Br1d!#Br+VO2S9W!sA,e!sN/f!#Br18Q!s<&O2Q9W!#Br+!#DN2!#Br$T!#Br%S!#Br%i!#Br0!}D'!#7+QmO4S9!$R:4\!#7+5bO1S9!$R:H8mO2S9!$R:49!$R:29YQ8iO2Q9!$R:>9!$R:$9!$R:2k!#7+'if\Q8cQ8jQ8kQ8lQ8mQ!#[M%!#[3,8pQ!#ZW%8rQ8sQ!#YZ7!v2$f8O5f4!#7+6m!#7+0n!#BfC!}E$[!#74&b!#Bi'U!#7+=3!#Bi;3!#BiS3!#Bi?3!#Bi;3O4f^fZ!#6u93O4fNfV!%6D$f!t$<g!sb;BfR!#6l93!#Bi;3!#BiB3!#Bi>3f4O2f>O5f:!#BiK4O4S9\O1S9]!#6}F5O4S9^O1S9_!#6}25!#6}'6!#6}n!~LTnO4S9`O2Q!+e['1!~-'!~V%]!~,-1!~V&uO1S9a!sN+!'M}-1!+]3$!~f21!~f+90O2S9b!~f5a!~f3aQ8vO2Q9b!~f?!&oW$!sJ'!~f+l!~f+vf]Q8{Q8|Q8}Q8~Q90Q!#Zy%!#Z_,93Q!#Z'%95Q96Q9!%mV:nf9O5f5!~f7n!~f1o!#Bl@!#^_&fc!#Bl-\O!$@O=24!~c<4!~cT4!~c@4!~c<4O4f_f[!~c:4O4fOfWfKfG!~c:4!~c<4O4fCfS!~c:4!~c<4!~cC4!~c?4!~c$?O5f;!#BH6!}r$c!~IG6O4S9dO1S9e!~I36!~I+7!~Im!#B@Qo!#B@%op+01jO2S9fO!#B@,l!#B@,f!#B@'!sS'!#B@3n!#B@?!#hz%!#[k$!#B@&!#{d+!#BZ$p!#BT5!#B@=lO!#B@1h!#B@+fO2S9g!sA,i!sN/j!#B@198!s<&O2Q9g!#B@+!#Ct2!#B@$X!#B@%W!#B@%m!'kM5!#6iJ20!+L<$!#6f&3!#6f0`!#6,,4!#6f$!#N\$h!#6f74!#6f74!#6f+KO2S9i!#6f4h!#6f2hQ9AO2Q9i!#6f=!uG91!+Mn$!sa+!#6}'o!#5A&9Af`Q9GQ9HQ9IQ9JQ9KQ!#N|%!#Nb,9NQ!#N-%9PQ9QQ!#M17!t?$!#M&-!#6}/21!#6}/22!#BeB!}|97O4S9jO1S9k!#7G&f!#7G-j!#7G?7!#7G;7!#7GS7!#7G?7!#7G;7O4fbf^!#7G97O4fRfZfNfJ!#7G97!#7G;7O4fFfV!#7G97!#7G;7!#7GB7!#7G>7f4O2fBO5f>!#C+K8O4S9lO1S9m!#7aF9O4S9nO1S9o!#7a29!#7a':!#7am!~R+a!}q-5!~R&BO1S9p!~R85!~R85!~R+!yB92O4S9qO2S9r!~l5!%LB29pQ9SO2Q9r!~lT2!~l'r!~l120!~l+SfaQ9C!|L:2!|L<2!|LT2!|L&9q!|5:2O4f]fY!|5:2O4fMfU!%hj$f!t{<g!sb;AfQ!|5:2!|5<2!|5C2!'+@:22f=O5f9!#5m62!#5m03!#El@m!#5K&g!#5K-l!#5K?8!w}<8!w}T8!#5K?8!#5K;8O4fcf_!x<:8O4fSf[!%1g$f!t$<g!sb;GfW!x<:8!x<<8!x<C8!#5K>8f4O2fCO5f?!#El6nO1S9s!#51F:O4S9tO1S9!''w22:!#51';!#51j!#EjP23!#Ej$23p+01nO2S9!'&x-20!#Ej,!'&x'!sS+!#Ej222!#Ej?kp+01jp!#^c$!#Ej&hp!#F+0p!#E~5!#Ej<20O!#Ej1l!#Ej+vO2S9w!sA,m!sN/n!#Ej2[!uK'2Q9w!#Ej+!#GF2!#Ej$\!#Ej%[!#Ej$21!+296fc!#8p,7!#9Q%\O1!#9N78!#9N78!#9NA5O4S9xO2S9y!#9N31U!#MR%z!#9V2zQ9cO2Q9y!#9VS5!#9V&y!#9V13!#9V'cfdQ9_!#4W95!#4W;5!#4WS5!#9V&x!#4@95O4f`f\!#4@95O4fPfX!%]+$f!t{<g!sb;DfT!#4@95!#4@;5!#4@B5!#9V;5f@O5f<!#9V65!#9V06!#HEX;O4S9{O1S9|!#9x&j!#9x-{!#9x?;!xG<;!xGT;!#9x?;!#9x;;O4fffb!x^:;O4fVf^!%#$$f!t$<g!sb;JfZ!x^:;!x^<;!x^C;!#9x>;f4O2fFO5fB!#HEK<O4S9}O1S9~!#::F=O4S:0O1S:!$DC22=!#::'>!#::k!#5K29!#5K79!#5KA6O4S:2O2S:3!#5K7dO1S:4!#5K1:4Q1N!sB&5O2Q:3!#5SS6!#5S%!sa'!#5S'4!|n':5feQ9e!|2:6!|2<6!|2T6!|2&:2!{s:6O4faf]!{s:6O4fQfY!%^Y$f!t{<g!sb;EfU!{s:6!{s<6!{sC6!#5S;6fAO5f=!#5S66!#5S07!#H'@~!#51&k!#51-}!#51?<!w}<<!w}T<!#51?<O4S:6!x?:<O4fgfc!x?:<O4fWf_!%$X$f!u=<g!sb;Kf[!x?:<!x?<<!x?C<!#54><f4O2fGO5fC!#545!#4C$7!#4rF>O4S:8O1S:9!#4r2>!#4r'?!#4rh!#H+Q7!#H+%7p+022O2S::O!#H+,4!#H++::!#H+'!sS'!#H+36!#H+?op+01!#{T$!#H++lp!#HF0p!#H@5!#H+=4!#H+120!#H+'::O2S:;!sA,1!sN/2!#H+2k!uK'2Q:;!#H++!#I`2!#H+$`!#H+%_!#H+%5!#H+2!#9:-;!#9:7<!#9:A9O4S:<O2S:=!#9:7nO1S:!$E52:>Q9sO2Q:=!#92S9!#92&!'=5127!#G_'sfhQ9o!#4399!#43;9!#43S9!#92&<!#3q99O4fdf`!#3q99O4fTf\!%Rs$f!t{<g!sb;HfX!#3q99!#3q;9!#3qB9!#92;9fDO5f@!#9269!#920:!#G_X?O4S:?O1S:@!#9T&n!#9T,:?!#9T??!xG<?!xGT?!#9T?!t8$d!s@:fjff!x^:?O4fZfb!$u}$f!t$<g!sb;Nf^!x^:?!x^<?!x^C?!#9Q>?f4O2fJO5fF!#G_K@O4S:AO1S:B!#9kFAO4S:CO1S:D!#9k2A!#9k'B!#9ki!#532=!#53A:O4S:EO2S:F!#537tO1S:!%o]2:GQ1N!sB&HO2Q:F!#5;S:!#5;&!$H#128!#GG'HfiQ9u!{r::!{r<:!{rT:!#5;&E!{[::O4fefa!{[::O4fUf]fQfM!{[::!{[<:O4fIfY!{[::!{[<:!{[C:!#5;;:fEO5fA!#5;6:!#5;0;!#5;?:!'m]&fo!#4q-A!#4q?@!w}<@!w}T@!#4q?@!#4q;@O4fkfg!x<:@O4f[fcfWfS!x<:@!x<<@O4fOf_!x<:@!x<<@!x<C@!#4q>@f4O2fKO5fG!#GD6CO1S:I!#4WFBO4S:JO1S:K!#4W2B!#4W'C!#4Wf!#GBQ;!#GB%;p+026O2S:LO!#GB,8!#GB,L!#GB'!sS'!#GB3:!#GB>23p+022p!#f#$!#GB%20p!#G\0p!#GV5!#GB=8!#GB24!#GB+LO2S:M!sA,5!sN/6!#GB2|!uK'2Q:M!#GB+!#Hv2!#GB$d!#GB%c!#GB%9!#GB5!#8w'?!#8w':!t-%!#8Z3!#M~$N!#8Z2NQ:7O2!#9[?=O4S:OO2S:P!#8wS=!#8w&P!#8w1;!#8w'7flQ:!+#_92=!#3x;=!#3xS=!#8w&O!#3a9=O4fhfd!#3a9=O4fXf`fTfP!#3a9=!#3a;=O4fLf\!#3a9=!#3a;=!#3aB=!#8w;=fHO5fD!#8w6=!#8w0>!#G4XCO4S:QO1S:!'O''r!#9A-Q!#9A?C!xG<C!xGTC!#9A?C!#9A;CO4fnfj!x^:CO4f^fffZfV!x^:C!x^<CO4fRfb!x^:C!x^<C!x^CC!#9A>Cf4O2fNO5fJ!#G4KDO4S:SO1S:T!#9[FEO4S:UO1S:V!#9[2E!#9['F!#9[g!#4k/8O1S:W!#4k2WQ1N!sB&X!#4sA>O4S:YO2S:Z!#4sS>!#4s&!$Wg12<!#4s'XfmQ:9!{R:>!{R<>!{RT>!#4s&Y!{;:>O4fife!{;:>O4fYfa!%Rm$f!t{<g!sb;Mf]!{;:>!{;<>!{;C>!#4s;>fIO5fE!#4s6>!#4s0?!#Fl@!&,s&fs!#4Q-S!#4Q?D!w}<D!w}TD!#4Q?!};$[!x?:DO4fofk!x?:DO4f_fg!$vu$f!u=<g!sb;Sfc!x?:D!x?<D!x?CD!#4T>Df4O2fOO5fK!#Fo6UO1S:\!#4:FFO4S:]O1S:^!#4:2F!#4:'G!#4:d!#FmQ?!#Fm%?p+02:O2S:_!#Fm-<!#Fm,_!#Fm'!sS'!#Fm3>!#Fm?7p+026p!#dh$!#Fm&4p!#G/0p!#G%5!#Fm=<!#Fm28!#Fm+_O2S:`!sA,9!sN/:!#Fm1:@!uK'2Q:`!#Fm+!#HI2!#Fm$h!#Fm%g!#Fm%=!#Fm2!#8Z'A!#g-'!#8W&1UQ:CO1Q:I!#8TAAO4S:aO2S:b!#8TSA!#8T&!$]U12?!#8T'IfpQ:D!#3U9A!#3U;A!#3USA!#8T&a!#3;9AO4flfh!#3;9AO4f\fd!%GN$f!t{<g!sb;Pf`!#3;9A!#3;;A!#3;BA!#8T;AfLO5fH!#8T6A!#8T0B!#FIXGO4S:cO1S:d!#8v&v!#8v-c!#8v?G!xG<G!xGTG!#8v?!t8$d!s@:frfn!x^:GO4fbfj!$m#$f!t$<g!sb;Vff!x^:G!x^<G!x^CG!#8s>Gf4O2fRO5fN!#FIKHO4S:eO1S:f!#95FIO4S:gO1S:!&?m22I!#95'J!#95e!#4X2JO1Q1N!s-$S:i!#4`ABO4S:jO2S:k!#4`SB!#4`&k!#4`1@!#4`'ifqQ:K!{?:B!{?<B!{?TB!#4`&j!{$:BO4fmfi!{$:BO4f]fe!%Ht$f!t{<g!sb;Qfa!{$:B!{$<B!{$CB!#4`;BfMO5fI!#4`6B!#4`0C!#F6@!$]f&fw!#4>-e!#4>?H!w}<H!w}TH!#4>?!}$$!+TX92HO4fsfo!x?:HO4fcfk!$n]$f!u=<g!sb;Wfg!x?:H!x?<H!x?CH!#4A>Hf4O2fSO5fO!#F66gO1S:!$]XGJO4S:nO1S:!$]X3J!#4#'K!#4#b!#F4Q!+S<%2Cp+02>O2S:p!#F4-!+S?,:p!#F4'!sS'!#F43B!#F4?;p+02!#Dn$!#F4+8p!#FN0p!#FH5!#F4=@!#F42<!#F4+pO2S:q!sA,=!sN/>!#F42R!s<&O2Q:q!#F4'!#Gh3!#F4$l!#F4%k!#F4%A!$OE6!#8G&SO1Q:T!#8?':[O2!#7zSE!#7z%!#9&>EO4S:r!t''!#8D'C!#8D'\ftQ:V!#3E9E!#3E;E!#3ESE!#8D&!&H;92EO4fpfl!#3'9EO4f`fh!%>>$f!t{<g!sb;Tfd!#3'9E!#3';E!#3'BE!#8D;EfPO5fL!#8D6E!#8D0F!#E~XKO4S:sO1S:t!#8f&z!#8f-s!#8f?K!xG<K!xGTK!#8f?!t8$d!s@:fvfr!x^:KO4fffn!$oy$f!t$<g!sb;Zfj!x^:K!x^<K!x^CK!#8c>Kf4O2fVO5fR!#E~KLO4S:uO1S:!%kRF2MO4S:!%kR42M!#8z'N!#8zc!#42PF!#42EFO4S:x!#423D!{M+NQ:]O1fuQ:^!zn:F!zn<F!znTF!#47&!$[I:FO4fqfm!zW:FO4fafi!$nC$f!t{<g!sb;Ufe!zW:F!zW<F!zWCF!#47;FfQO5fM!#476F!#470G!#EU@!%lQ'{!#3m-!zz$y!#3p=!{H$z!x':!sC${!x-R!,1|%S:|!z-:!s|$}!xK:!sC$~fwfs!xN:LO4S;0fgfo!$nX$f!sK<1!xT:!sC$2f[fk!xW:!sG$3!xZ:!sC$!x]BLO5S;!#49=Lf4O2fWO5fS!#Ev6w!&15G2NO4S;!'zz42N!#3t'O!#3t`!#EnQ!+Rn%2Gp+02BO2S;7!#En-!+Rn,;7!#En'!sS'!#En3F!#En??p+02>p!#b[$!#En&<p!#F00p!#F&5!#En=!+S722!+S7+;7O2S;8!sA,!+S7-2!+S72:d!s<&O2Q;8!#En+!#GJ2OOp+020!#En%o!#En%E!#En8!#8<FH!#8</:l!#7z3G!#E-'mfxQ:h!~s:I!#7u;I!#7uSI!#?e?I!#?e;IO4ftfp!~d:IO4fdfl!$ly$f!t$<g!sb;Xfh!~[:I!#84;I!#84BI!#84;IfTO5fP!#846I!#840J!#EEXOO4S;9O1S;:!#8V&~!#8V,!sA%;!#8V=!sg$<!xd:!sC$=!xgR!,ff&;>!xj:!s|$?!xm:!sC$@fzfv!xp:!sG$Afjfr!$m6$f!sK<B!xv:!sC$Cf^fn!xy:!sG$D!x|:!sC$E!y#AOO5S;F!#8V<!,ff$ZO5fV!#EiKPO4S;GO1S;H!#8sFQO4S;I!#8s4!,fW'2R!#8sa!#3f-H!#Db-nO1fyQ:!$XL:!,_d;2!,_dS2J!#3k?J!#3k;JO4fufq!yy:JO4fefm!$k9$f!t$<g!sb;Yfi!yp:!,_{;2!,_{B2!,_{;2JfUO5fQ!#3k6!,_{02!,_{@;!+R\&p+01@!#3L-!z5$!,Jx=!z[%K!xE:!sC$L!xHR!,`+&;M!xK:!s|$N!xN:!sC$Of{fw!xQ:!sG$Pfkfs!$kN$f!sK<Q!xW:!sC$Rf_fo!xZ:!sG$S!x]:!sC$T!x`APO5S;U!#3L<!,`+$[O5fW!#3L5;I!#D|HRO4S;V!#3/4!,`%'2!,`%_!#DzQ!+Qg%2!$+Q$O2S;W!#Dz-!+Qg,;W!#Dz'!sS'!#Dz3!+Qg?!#dI$Bp!#aI$!#Dz&!t5$!#E<,p!#E65!#Dz=!+Q|22!+Q|+;WO2S;X!sA,!+Q|-2!+Q|2:t!s<&O2Q;X!#Dz+!#FV2!#Dz$4!#Dz$23!#Dz%!+Qr2!#7O'!,[%':vf{Q:yQ:zQ:{Q:|Q:}Q!#N>%!#M|,;1Q!#MH%;3Q;4Q;!#42:L!#LD-!#420!,FB02N!#@wXSO4S;Y!&/X'p+01C!#4Q-Y!#_>?S!#9j;S!#9jSS!#9j?S!#9j;SO4f~fz!#4?9SO4fnfv!$f9$f!t$<g!sb;bfr!#469S!#9j;S!#9jBS!#_>>!,F@$^O5fZ!#@SKTO4!#4DHUO4!#4A4!,FQ'2!,FQ_g03ZDS;Z!#le$!ue&fQ!%=&$;6!$4%$@!#N>$f~f0O3pB012SfIp+02Hp+020fQfMO2O6!sL&}!s@$O3Q!s|$p!}8$1@!},,!,1-';Hf0Q;JQ;KQ;LQ;MQ;NQ!#:G%!#:,,;QQ!#9Q%;SQ;TQ!#8T7p+02P!#8M-!},1Q!},1R!},YWO4S;[O1S;!&V+&f7!},/[!},@W!},<W!},TW!},@W!},<WO4!#33$~!}0:WO4frfz!$P5$f!t'<g!sb;ffv!}0:W!}0<W!}0CW!}0?W!}0$bO5f^!}0LXO4S;]!}3IY!}37Y!}3+Z!#>N~!#>N1R!#>N%Rp+02MO2S;^!#>N-O!#>N,^!#>N'!sS'!#>N3Q!#>N?Jp+02!~B%!#>N+Gp+02Fp+02Ep+02Dp!#>w0p+02@!#>N=O!#>N2K!#>N+^O2S;_!sA,L!sN/M!#>N11NQ;V!u<%!,qt$;_!#>S+!#@>2!#>S$;!#>S%:!#>S%P!#>S-S;`i2T4Hupd!w_$Ti2U5Hhea!s5%Ui2V4nxt!&2]$V!#4x+!,Ll';!tu$IQ;;Q;<Q;=Q;>Q;?Q!#Tj%!#TP,;BQ!#St%;DQ;EQ!#Rw7!vJ$!#Rp-!#4{0!,?'02Q!#4{XVO4S;a!#?&-2P!#4{-a!#4{?V!#4{;V!#4{SV!#4{?V!#4{;V!#4{$Bf}!#4{9VO4fqfy!$6e$f!t'<g!sb;efu!#4{9V!#4{;V!#4{BV!#4{>!,?+$aO5f]!#4{2;!$P21;]!#4E4!,>_'2!,>__!-N^$ZbS;bQ1g!uB;!-o8cp+02O!zi$1RQ10p+02QO2O@Q10Q1DQ2v!s>,RO2!-[&%0O2S;!,&2$g03\0S;!y24f1!vX%!%5c%1AO!/j3%p!-Ps$]BS;eO!$mI$O2S;fO2S;g!u}%i2W1g!u|$WQ;`p+01WQ!u|~!u|&Q!u|1S!u|:UO2S;hQ!uu$!u#'!tz%f!sF%Q2AQ2vQ;h!yA%`Q;!|G8UO4Q;f!sH?V!sH$!#:=Q!'yN%2W!wx&S;!'[g-2!'yN,;!'[g'!sS+!#:=3!'yN?2Op+02Np+02!'yN+2Lp!#R^&!#:\,p!#:V0!#:==!'yN22!'yN+;iO2S;!'[g+2!'yN-2!'yN2;\!s<&O2Q;j!#:8+!#;v2!#:8$@!#:8%?!#:8%!'yQ2!wh9X!wh$f1!sE:Z!{i&!$gz'!#8U:[O4S;kO1S;l!|5%;lQ!$Xa$!sf1UQ!sL%m!#42$;m!$&+?!s|$nO2S;o!sq0g00GJS;pQ46O1Q1p!s{&q!s{&qQ4!$wt%`g03^WS;r!#9v9!t/$sO1!{%$r!#:%9[O4!sH%!u=+;n!u[&n!u[5F!-WQ$;t!#9e9!tA$u!tx&u!-X50!s%5]!-X:%!s$0S;v!}P+!$2r:!u'+;rg02K3S;w!uRHg03_jS;x!u1<y!uq&y!#5O%!t2'17gS;z!tYD3a9S;{!sMB!#<U9!sH0g!t9EbGS;|!ulJ0\RS;}!ul<~!ul&~!ul-!#yC%L!s[:Q2Z!/la$OZS<0!sa$JO2!{l$!/u1$n010!s#$2000!'V_%;!&{H9!u%7194S<1!sM,g01:AS<2!u;;<3O3S<4!u@%<4!/p<%1FQ18O1S<5O2S<6!}i3g02EgS<7!su,Q!sn%8!{%%<8Q!}S1!s^,7ZS<9!s^4!/qd%<:Q!t;'!0&2%Q;sQ2sO3O1!s~$!s`0!uJ8\O4O3!#3F?\O4S<;O2O!/q|%!tt&!t?+n!0'$%!#~V7g01?8S<<!tI;2!#~[$!xT$Q<0!#3h9\O4Q2sO2S<=!xf'Q1Y!xi1Q!tr$!#BD%!#4c$cVS<>!yo;!$$TM!tw5=!xc'!z@4!tU6deS<?!t;$@!vX$I!/pP%S<@Q1If0!#4m,9!-el'2i2X1cpB012XS<AQ3!0/$'!#I6?[O4O3S<B!$IR%I!uW&<BO2Q<5O2!#3l$gJS<C!|/<O2!s$Q!#@%Q\!#@%%\p+02WO2S<!+:Q-2!/gg,<!+:Q'!sS+!#@%3[!#@%?Tp+02!uP$R!#@%+Qp+02Pp!#@H0p!#@B0!#@%=!/^i/p!#D9$!sR&<DO2S<!+:Q+2V!sN/W!#S@4!#>F8\!uS'W!t7$<!+:m+!#A~3!#@E$E!#@E%D!#@E%Z!$1$2!#?aC]O4O1S<F!#3^%F!#?^9!sc9^O4S<GO1S<H!#4~%H!#3X?!sV$IO2S<J!t31!#?s,!sv%K!sv&K!#?s+Q!#?n;!s}$L!#?nA^!#?n3<I!uk&I!uk4!#?f;!t9$M!tk&MQ!#?1E^!#<e,!#?+8!th5!#?#8!tJ$N!u&&N!#?#/Q!#>z8!tJ0{!sHC!#>u8^!#>uC!t40|!uXJ}!uX<O!uX&O!#>kI^!#>k&Q<0!s\$!#>f]!y;6!#>a,!#<89!u+$PO3S<Q!u1&QQ!#>I4Q!#>D0!sV$R!y_&RQ!{w1!sY+9!sY4S!t1&S!#>?3<L!#>?P_O4S<TO3S<U!}k@!sN$VO2S<W!#>H9<I!#>H>Q!#>C8_!#>CK!tO$X!#>F%Y!#>F=V!#<o/Q!#>A8^!#>AP!tu5Y!#>A=!tP3?!sX$!#=[K^!#=[$Z!#=[2Z!#=[+Q!#=V8^!#=VW1!#83F!wE$[O1S<\!zm&\Q<WO!#7f;!sQ$]!sQ&]!#7f0<X!#7LA_!}75V!{X&V!#7LL!u%$^!tQ&^!#7LF_!#7LC_!#7LI!tJ$_!u&&_!#7LF_!#7LC_!#7LC_!#7LC_!#7LC_!#7LI!uX$`!uX&`!#7LI_!#7L/`!#7L__!#7LATO3S<a!to&a!#72D!sV$b!yE&b!{C2!sY+U!sw&U!#6x4X!#6xP`!#N9C`O4S<cO!#N9:<V!#6oU`!#6oK`!#N4'd!#6l=c!#6lF_!#6lP!tr5d!#6l=c!#6l`_!#6l$e!#6l2e!#6lC_!#6lT!#MBQ`!#MB%`p+02[O2S<!&d{-2!/w,,<!&d{'!sS+!#MB3_!#MB?Xp!#g%&V!#MB+Up!#M\0p!#MV5!#MB=!/wZ/p!#MS$!#MB&fO2S<!&d{+2Z!sN/[!#MBJ`!uS'!/wi$<g!#MB+!#O:2!#MB$I!#MB%H!#MB%^!#MB;!#;P:aO4O1S<h!#30%h!}y@aO!&$,&1!#;l5!t/9b!t/%i!t/&i!#LkFbO4S<j!#<EAb!#603!u'9!ss$k!#5?%k!#<_L!s^$l!u,&l!#<_Fb!#<_Cb!#<_I!tJ$m!u&&m!#<_Fb!#<_Cb!#<_Cb!#<_Cb!#<_Cb!#<_I!uX$!#jS%<n!#<_Ib!#<_/n!#<__b!#<_A2!u+<oO3S<p!u1&p!#<yD!sV$!#nH%<q!|o&<k!|X1!sa+9!sa4r!t9&r!#=;4j!#=;PcO4S<sO3S<t!~F@!sN$uO2S<v!#=D:k!#=DUc!#=DK!tO$w!#=G%x!#=G=u!#=GFb!#=GP!tu5x!#=G=u!#=G`b!#=G$y!#=G2y!#=GCb!#=GU1!#7]Kc!#7]$z!zu&z!#Lb1w!#7CAc!|l5u!{,&u!#7%L!xu$!0bd%<{!#7%Fc!#7%Cc!#7%I!tJ$|!u&&|!#7%Fc!#7%Cc!#7%Cc!#7%Cc!#7%Cc!#7%I!uX$}!uX&}!#7%Ic!#7%/}!#7%_c!#7%AsO3S<!#vf%<~!#6gDsO3S=!0_t%=0Q<vO!#6_6t!sw&t!#6M4w!#6MPd!#LbCdO4S=!}[$!#6D8u!#6DUd!#6DKd!#Lb&=2!#6A<!tm$!#6ACc!#6AP!tr4=2!#6A<!tP4!#6AQcO4O3S=3!#6A1=3!#6ACc!#6AR!#L`Qd!#L`%dp+02_O2S=4O!#L`,!08_,=!wb$d!sS/!#L`3c!#L`?\p+02[p!#p?$!#L`&Yp!#Lz0p!#Lt5!#L`=!094/p!#Lq$!sR&=4O2S=5!sA,^!sN/_!#L`Jd!uS'!#4'$=5!#L`+!#NX2!#L`$M!#L`%L!#L`%b!#L`7!#:}CeO4O1S=6!#33%6!#K\FfO4S=7!#;?Af!#5&3!~x9!ss$8!#49$=8!#;YL!s^$9!u,&9!#;YFf!#;YCf!#;YI!tJ$!$'4%=:!#;YFf!#;YCf!#;YCf!#;YCf!#;YCf!#;YI!uX$;!uX&;!#;YIf!#;Y-=;!#;Y_f!#;YA2!u+<<O3S==!u1&=!#;sC!sV%>!y_&>!#:d%=!&5y&1!#;{19!sa4?!t9&?!#<53=7!#<5Pg!#<5CgO4S=@O!#<5:=8!#<5Ug!#<5Kg!#<5'A!#<5=@!#<5Ff!#<5P!tr4=A!#<5=@!#<5`f!#<5$!$0<2=B!#<5Cf!#<5S!#;]$gp+02bO2S=C!/qx$eF!#<LNh!0|h$!#<<&!0C4+!'^g$d!sJ$p+02c!#<;5gQ33g03fXS=Dp,1Ap,2log03glS=Ep,!0&s+Q1T!#;_4eO2O2S=F!tP$3nQ1>!$X0%0!$X0FiO4S=GO1f1O!$X0&c!s2&Q1pQ!sA+!zM9i!$X0;i!$X0Si!$X0?i!$X0;i!$X0$Up!+FK$e!sJ>Ep!,%I&Af|!#819i!$X<;iO4fxp+01!+Z09!sa%h!s@<!$X?>i!%'2;iftO5fpOHO4pB012E!0vru!#@p/fOK!#C`<`p+02_p!#f]$!#C`&]p!#Cz0p!#Ct5!#C`+=F!#B|-aO2S=!0Ji&0O2S=!-/;+!}F%J!s6,c!#CQJhO4S=KO1S=L!s^&S=MO2Q=I!uh,!#ER2!#CZ$Q!#CZ%P!#CZ%!0KK,g03iA!}V+!{x:h!{x<h!{xTh!{x@h!{x<h!{T%Tp!+1'$e!sJ>Dp!+kB&!+F69!t5%g!s@:fwp!+kl$h!sa<!{\?h!{\<hfsO5foQ2!1Mg$ap!#6>,S=NO!1>w%f0Q=NO3S=OeS=PQ=O!1@b'p!#5p$S=QO1S=R!#>z%1lQ=QO1O2S=SQ!1@f:p+02jO4S=TO1S=U!sp+V!1@r+!s<+!#<0&W!s9,S=WQ=U!1@x+!s=$Q=U!sS+=!{x$e!1@~$S=X!{0@k!#8s&fO2S=Y!t;$}Q1~Q21Q24Q28Q!1>B/3!1>E$=ZO1S=[O2S=\!1>J+=[!#A^$1!1>J&!sH%]!#@Y&S=^!s/'_!1>J/=[f!1>J2=`!1>J/!sk,pB1!sF$aQ2;Q2>Q2?Q2@Q2CQ2=Q2DQ=^f7!1>5$=b!1>5$Q2EQ!1>'-Q2HQ!1=o%Q2J!1=:6Q!1=Q8Q2P!su$Rg03jQS=cQ2UO4Q2VO7S=dQ!1<z&=dO8Q2YQ2\!1;r$!1;f$!1;]$!uS$5S=eQ1@Q<@!vK%f!yF$f!uU-5S=!#<M%p,3HA0O2!1;B&Y!1:H&!sw%Y!1:`$!1:~$!1;2-!1:~-!1:r$!sV%i2Z!sh'4!s8$Z!s+$<!s+$=!s+$?i2[6heq_n'!s6$[Q!{`%=RQ=SQ=VQ=XQ!y?;=\Q=_Q=`Q!we=Q!w^+!s%%!wd2g00dVS=h!sA$GQ1@f2O2f1!s2&3O2S=iO4S=j!x2_g03k8S=k!t3$UQ!1BF%!1SP%2S=lO3S=mQ2S!sA'B!sA+n!x`+o!x`,o!x`Ci2\4__x!$tj$\i2]4__x!%'K$]!v%,1cQ1Tf0!x~%pf2!#Kw$1Tf1f!~$$qf3!{l05!s+$\!s+$]f0!#9,$;e!yN%4HAloO!xS%6!xk%!x}-!yCH!s+$!y76!s+$[!#Dg/=Fp+02cQ=M!$i|$aQ!#;`$bQ1pQ=KO1!#@a9hO4f{!#?X7!#>K0!#?g,!#>OI!#@7Z!$%o@fp!%XB%1]!{}~1@Q2hQ2Fg00_cS=rg00`OS=s!$^P$bBS=t!s1&kS=uQ=ug00:XS=vO1O1S=wO2Q!sS$Q!sN$Q=uQ!sA$2!s6'vO2S=xO3O3g00cJS=yO2!}?'O3!#6#'!|saQ!1LH%!$ey4!1]3'3!s+-!$f&7!$f0%=zO2S={!}G$!#6q&!}4+!tiXUQ2Sg03k[S=|!v1$lQ=nO3S=}!t,h!up'2eO1S=~O2S>0Q2SQ!#3E+>1!t0,!txDQ!ts+>0!#OB$VO7O8O8!#3~B!#3v$!#3n5=z!1NI%f1Q1Ef2f!1Xk%cQ=!%Yd%cf3Q1Ef4Q=~O2O!1Wc/!#41>8stack_ofg03l>S>2O1Q1{p,2lop,4Hlo0p,5HlenEp,4Hs96O!#4K$!#4Qw!}Y{!#?8rUQ=cg03mRS>3!yV-YO2S>4Q12!|+%3S>5!yU+6!yU+>6!xtC!ss$If0!&j~%If1!s0$!x5/f0!wl$5Hsp63!#?U&!w%-!wYlfH!w[wp-0!{E-!s%-2hQ2FQ=r!#5f3!s%/wO1O1S>7O1S>8O1S>9O1S>:O2S>;!s_0>9O2S><!s:17O2S>=Q=xO3S>>O3S>?O3Q!#6Q$!tL'>?Q!#6b0!#6d-h!ss$!s+-!#@z$5O2S>@f7g00eRS>A!yT$O4f2Q!s2,!sd=6O2S>Bf7!sS-7!sG0!u,$C!sG/O4f3!sC&4O2S>DO4O4!{?Bg03n5S>E!sB;YS>F!sB:o=S>G!sB7f9O6!|?B!#Bt'3Q1CO1S>HO1O2S>Ig00jnS>JQ=l!#5}&7Q!tQ9!t1G3lO2S>KQ2S!sw,!s^A>IQ>JQ>K!}_+L!tQ$!#9DA!tp:=d!#8kF>I!ua+S>M!#:W_!#<R%!v}%ZO2S>N!u?+O!t$`>N!#:f+!t-&!za$PQ=n!#:q'S>Q!vHD!#;~+!vS`!x=+S>R!#<:&!#<>Pi2^4__x!s@%^i2_4__x!sH%_i2`4__x6!s4$`i2a4__x7!s4$ai2b4__p!0OE$bS>S!#4k;1eQ1`f7!#W1%6f1!1oE,5!#ds$!s@&5!1oC&`Q=fQ1cf!+iC$!#=g$z!#3Q$TQ1cf6Q1Ef7f5O2O2S>U!#>/%!wP$VQ!%:G+!s8%W!#>59!#>A=!s+$^!s+$_!s+$`!s+$a!s+$bS>X!&~B%!#W5937O4S>YO1S>Zp+032O2f;!s/$!#?'+!#?H'Q>2O1Q>Zf?f<!#Ii%!#?G7!#9v$!#?G~!#?Go!x}&!#?JT!{v:!#6c93!#6cCUQ=cQ!#?w$!#?l%\!#?l$[!|I+\!#51,>\!|LHb!{U'`f1!#?|$!#~N&If1!1rR2!yr%b!&dx'>ZO2Q>ZfIO!t#%!xC~!xCt!s%%!~H:!#@>E>:O1S>]O1S>^O2S>_!sJ&>;!#?b%`O3S>a!#?`1!#@9/]O2S>b!s^'!#@V18O2S>c!sr$O3S>d!#@S%S>e!st&!s/+!tm5>^O1S>fO2S>gQ>a!#A6'!#@}+!#A%A>@f:!#@,/9O2S>hf6!s5&:O2S>iO4!#A6K!uD$jf:!sS,S>kf:Q>CO4f3Q!#@kGQ!#@f8!#?6]!#R_%ZO1S>l!#@A$mQ=c!#?CJ!sk+!#@~&nQ>JQ>m!}F+o!#@|<!~e:<O6S>p!#=RA!t5$!#B0,!#R}bRQ2S!#AZ+!#ASY!uG:=O6S>q!#AnGn!#DQ+!#Ak_l!v=$!#TQ$!#@o-BQ2c!wn%r!#X[,!#b#$>sO3S>tQ>K!#A4'!u~q>O6S>u!xGBrQ=cQ!#7v'!xEe=c!ur&2dO2S>v!uPK!#E2C!#DGf>R!x6D!v+1!#DD+!#DLT!#DD$!#D<$!#D4$!#D+&c4__x8!s4$ci2d4__x9!s4$di2e5__x1!#oj$e!#;u$i2f4__p!#ga$fi2g4__p!#ga$g!#9LJ!#s^&f9!#Dd,8f9O3S>wO2Q1`f:!s<+1!#Dz&cQ1Jf!/9P$f=Q1cf2f!&{^$!sP%4Q1EQ1Ef9!{</x!sI$3Q1`f@Q1If:Q2<O2S>!%F6%1J!#7p$z!#Eo%9O2S>{Q1cf:Q1Ef;f9!#Eo$|!#Eo%!sS$}!#Fq%9f:O2Q>y!#ElE!#F+fc!s+$!%as$e!#?n$!s+$f!s+$g!#?z%!uq%!1pT+>~!u^&?O2S?0!#wF$32Q>ZO2S?1Q>Zf;!$0&'34O2S?2!sd&!$0F%!#Ff8!sl$!#Fh&Mp!$Ew&^!#Fk%0p,3HBf!#G$9F!zd$!#ltx+02E!#Zq~!#Zq3!#A\4>_Q!#@='!#i=6!#>a3!#?Z%Bf8!#?2,8!s='j!s=/O4f2Q=i!#?R,!sA&!sV+!s<&C!ss04Q>@O4!#?JF!#;pE!#9E%7O2S?!#8{a!#7gE!#;]'!#>SC!#uv/BQ15O1S?!$:}$!#9Gs1[O2S?5!utJ!s}@?5!#=F3UQ>sO3Q?3!#<{y:O6Q!#MC/!#?NW!#Z;,2cO2S?6!#D#&?!v0b6!#Z;+>NQ=l!#Z0+?8!t$`!#o]%!#Yc'?9!#=<B!suAsQ!$&U-!vr$!#=:t!#=2$!#<m$!#<K?c!1,`&?:!$D6&!#;x%cf8!#Yx&!s;$6O2S?;!#<$%7!#<$%3!#<$+f!/Og&f<Q1If4!#Rs'cQ=zf!~X$<!s|$Q1Ef9!t%%S?=!#;m%8O2S?>!tQ'!sz%!tV%If!$S6&!#;t~!#;t'bf0Q>~f?f;Q?2!#ZV?!#;:&!#:l/]!#:q1!#:k7A!x=$!#s6~!#s6p=eQ=gf0p+031p+02X!#pm~!#<x~!#<x0!#<r2cQ>>O3S?!#oP2S?@!#UN@6!#<}+6!#T\,?A!#UB9!#<n&!#Ts$S?B!#<RD!#7SP8O6S?C!#JJC!#PP-S?D!#8'b!$3S&>nO3Q=cQ>5!#MS~!#MS<!ttAm!ti0!#6sm!#6g:`f6!#iF$5!#6L'Tf!%{z$1_O2Q>TQ>UQ>V!s@&!#i0$?E!#{#0!#57`bf0Q?0f;!#4y:f?!~:+Vp+02W!#4g9!}e%!~U~!~U~!~U+!~^<bQ??!#HRUCf9!~B-9!#HR+5!#HR>!~h1!s\+h!#3H0F!sx$!#`yI!#?tTg03oa!tF$!#jB,=Z!#5K$GO2!$3u/S?H!#3v:;O6S?I!#3Fj?3O3!$2Q,!s=$>rQ>vO3S?JQ>sO!#Ja~!#Ja%I!#JaHI!#_mn!tI%!#M7K!#G7@JQ2SQ?G!srJ!#HMD!#GmD!#G@D?H!uwBU!uw$!u''!#G@~012d!#7]?!#7f+Q!$si$=]O1S?Kf0O2f!$qI%1T!#zE$Q1EQ1Tf6f5O!$|j'!#zl&>zQ1cf:!#[^$!#Gr%!se,9f8O2Q=]O2S?LQ?<Q?=Q!#G-%cQ?K!#G%+=]!#G%~!#G%/d!#9&'1cQ1pQ>YO1S?M!tQ$f?!#zl'!2p=&!#zv;?MfA!$De'!#GD%,2HU!#9S9B!x9$!$;L~!$;Ls!s%/!#DSB!#8\,!#DC1!#D-F!#3>B!#QY0N!}aC!$T[,!#Br~!#BrI!#5N$=m!#Bri!w`32]Q=f!#BE0JQ?E!#B<`f!{^>!2Y/$!#P#$!#c[>!{-%!#~@~!#~@uQ1!#6&=!#B36!#}z'>dO3O3S?O!#}w7>_Q?O!#|e5!|dA4!#Ao+:Q>iO4S?P!#|PE>j!#BF0Q!#|F,!#C:+!#|K~!#|K1!#|3$!$;{+?RQ>oO7S?S!#Oa;!#{9G!sx-TO7O7S?U!#AkY!#z0B=n!#AA1S?V!#@P_>K!#ck+>t!#`a-!#E=h>r!#Q]Q!#4r@TQ1@Q?4O2S?W!s}m!#d`$>P!x4+X!vraP!#H#+?W!#hg&5O2S?Y!#d`,Z!t3a0Q2SQ?Y!su+[!#8UH!w`%=m!$W-$?\!#TW9!#D8{!#zM%!s+$f!#z4R7O2Q!#z$47O3S?]!#cq$^!#dJ%cf3!#xs%?_!sO&9!#d}%8!#z#,?`!,ES&IQ1T!sZ%!$Qu'9!#V9%{Q>|Q>}!sJ%Q1Tf8f9O2S?af:!sT&!#D`~!#D`1!#yY/f0Q?0Q!#x}%p+032!#D]Af?!#<#&!$@Z&!#dx&Bf63!$TG&!#<89D!xk$!#xmz1\p$1Eg040DS?bQ!%+q,Q!%+lEfO2O2f1!%+i==U!$i`$Tp+02d!s2&Q1pQ=TO1!3,k$r!$vA9!${P9j!${PSj!${P?j!${P;j!${+$Vp!/jr$e!sJ>Fp!-Jd&Bf}!${R9j!${R;jO4fyp+01!-S/9!sa%h!s@<!${l>j!${l;jfuO5fq!%+J~p!$k&/gf0OLQ3U!3K?%!s/~!s/~!s/7>!s%$`Q1DQ?bfI!%/#$fG!%-~/fFfEfD!%-u$fCfBfAf@f?f>f=f<Q38f;f!%,q'!|w53?!|w$J!s+$9f8f7f6f!%J@%f4f3f2f!'H4%k!%/N&EO2S?c!xV$Q3;f0!%J<,3Q1`Q2of0p!2'2f?dQ1!2;x&0!27x+S?eQ!';y&!%8[G3BO4S?f!3L5$!#37$3<!s2&Q1pQ!sA+!#3773!'xh;3!'xhS3B!#37>!t8%d!t8;!'kT&!+HR9!sJ'^p!+Rz&Zp!/YY$f!t:<g!sn>Rp+01!+Hd93!'y?;3!'y?B3!'y?;3Bp+01NO5p+01!+Hc'!&o`&3@f!/'U&!&oc%!s8&!22F$0O2S?gO!%A7,!#4$$O2i2h2t!$YH$hO2i2i2t!#@x$iO2i2j2t!#4R$jO2i2k2t!$;i$kO2i2l3x2!s_%lO2i2m3x!#AZ%mO2i2n3x!#Ao%nO2i2o3x2!sb%oO2i2p3x2!tQ%pO2i2q3x2!$=5$qO2i2r3x1!$=S$rO2i2s2a!$['$sO2i2t2a!tD%tO2i2u2a!tC%uO2i2v2a!tB%vO2i2w2a!tA%wO2i2x2a!t@%xO2i2y2a!$[q$yO2i2z2a!tM%zO2i2{2!&t}%{O2i2|2t!sP%|O2i2}2t!sP%}O2i2~3ra!3+g$~!%Z6Qkf3O!%Dh,!-$w+f3!%Dh'kp!#>$%!%Dh2jQ33f2!%Vk$!#76~!#76S!s/b!#7u0K!#7uuAO2O2!3X?$!#7u@mQ!#7j$l!#7j7!#6y$!#6gSDO4S?h!3YC$!#6g%>!s2&Q1pQ!sA+!#6g8!+Jb;3!+JbS3!+Jb?!t8%d!t8;!'{G&!'wP9!sJ&!,L2$hp!,k$&!'w\93!+Jq;!sn'Tp!-Ms$L!sd<h!s@<!#6g>D!#6g;Dp!2$A$p+01L!#6g3B!#6g3!s8%!#6]8!s-$h!s-&i!s-&j!s-&k!s-&l!s-&m!s-&n!s-&oO!#5z'!s-$q!s-&r!s-&s!s-&t!s-&u!s-&v!s-&w!s-&x!s-&y!s-&z!s-&{!s-&|!s-&}O2!~m~!~mT!s/b!#3T0L!#3T%H!#3TmBO2O2fM!#3TDn!#3T%m!#3TnEO4S?iO1fM!#3T'?!s2&Q1pQ!sA+!#3T8!+'a;3!+'aS3E!#3T?E!#3T;E!#3T$1p!+PU$e!sJ=!,y,$ip!-<Q&!'vy93!++2;!sn'Up+01!'w#93!++8;3!++8B3!++8;3Ep+01Q!#3T$M!#3T3C!#3T3C!#3T~!#3T~!#3T3!#AIQof!'r,/!-$$+f!'r++op+02!-$#52nQ33f6!#AI~!#AI~!#AI3!#4j0N!#4j%J!#4jmDO2O2fO!#4jC30!#4j%o!#4jnGO4S?jO1fO!#4j'A!s2&Q1pQ!sA+!#4j8!+S+;3!+S+S3!+S+?3!+S+;!t8$!,hd&!+Eo9!sJ&!,EA$kp!,fQ&!+E{93!+S>;!sn'Wp!-hT$L!sd<h!s@<!#4j>G!#4j;Gp!1sh$p+01O!#4j3E!#4j3E!#4j~!#4j~!#4j,!~e~!~eT!s/Y!#3C0O!#3C%K!#3C0G!#3C^EO2O2fP!#3CD1!#3C$30!#3CnHO4S?kO1fP!#3C'B!s2&Q1pQ!sA+!#3C8H!#3C;!+R1S3!+R1?!t8%d!t8;!+'6&0!#3C9!sJ%!,Qc$lp!#Mg&!+#t9!t:%g!sn>Xp!-X^$L!sd<h!s@<!#3C>H!#3C;Hp+01T!#3C$P!#3C3F!#3C3F!#3C~!#3C~!#3C'!#A#P33f!-y7-3!,{=+f!-y6'33p+02!,{<532Q33f:!#A#~!#A#~!#A#&!#4Y0Q!#4Y%M!#4Y0I!#4Y^GO2O2!41;$!#4Y@3!#4Y%2!#4YnJO4S?lO1fR!#4Y'D!s2&Q1pQ!sA+!#4Y8!+$P;3!+$PS3!+$P?3!+$P;!t8$!'rc&2!#4Y9!sJ%!#jt$np!,_>&!+N693!+$b;!sn'Zp+01!+N<93!+$h;3!+$hB3!+$h;3Jp+01V!#4Y$R!#4Y3H!#4Y3H!#4Y~!#4Y~{!#@n~!#@n~!#323R!#32%N!#320JfF!#32\HO2O2fS!#32D4!#32%3!#32nKO4S?mO1fS!#32'E!s2&Q1pQ!sA+!#328!+Z0;3!+Z0S3!+Z0?3!+Z0;!t8$!'~t&3!#329!sJ%!|U$!+d1$cp!,k;$f!t:<g!sn>[p!-rd$L!sd<h!s@<!#32>K!#32;Kp+01W!#32$S!#323I!#323I!#32~!#32~{!#@]Q7f!/tK-3!,sn+f!/tJ'37p!%PM$!#@]36Q33f>!#@]~!#@]}!#4H0T!#4H%P!#4H0L!/#<$!#4HX!$,W$U!#4HD6!#4H%5!#4HnMO4S?nO1fU!#4H'G!s2&Q1pQ!sA+!#4H8!2Sw;3!2SwS3M!#4H?M!#4H;M!#4H$9p!+Si$e!sJ=1ip!#ha&ep!-CN$f!t:<g!sn>]p+01m!#4H9!2TN;3!2TNB3!2TN;3Mp!1he$p+01U!#4H3K!#4H3K!#4H~!#4Hy!~U~!~UT!s/G!~y1U!~y&Q!~y1M!-V-$!~yYK!~s$V!~yE7!~y&6!~yoNO4S?oO1!4Tk$!~y$H!s2&!~y$!sA'!~y9N!~y<N!~yTN!~y@N!~y<N!~y%:p!--k$e!sJ=1jp!&,=&fp!/jx$f!t:<g!sn>^p+01!+U'9!sd%h!s@<!~y?N!~y<Np+01Z!~y%V!~y4L!~y4L!~y~!~yy!#@;Q;fC!#@;-!,lg+fC!#@;';p+036!#@;5:Q33fB!#@;~!#@;t!#470W!#47%S!#470O!-|o$!#47X!$%>$X!#47D9!#47%8!#47nPO4S?pO1fX!#47'J!s2&Q1pQ!sA+!#478P!#47;P!#47SP!#47?P!#47;P!#47$<p+028!#479!sJ%1l!#gd&!$5w$d!#479P!#47;!sn&`!#hO$!#478P!#47;P!#47BP!#47;Pp+01\!#47$X!#473N!#473N!#47~!#47q!~M~!~MT!s/>!~h1X!~h&T!~h1P!-\Q$!~h$D!~hSN!~b$Y!~hE:!~h&9!~hoQO4S?qO1fY!~h+K!s2&!~h$!sA'!~h9Q!~h<Q!~hTQ!~h@Q!~h<Q!~h%=p!+Zc$e!sJ=1mp!,@/%!$53$e!~h:Q!~h<!sn&ap+02!&IE9!sd%h!s@<!~h?Q!~h<Qp+01]!~h%Y!~h4O!~h4O!~h~!~hq!#?qQ?fG!#?q-!,ek+fG!#?q'?p+03!,ej53>Q33fF!#?q~!#?qk!#3~0Z!#3~%V!#3~0R!/,8$2Q37fF!#3~R!$#w$[!#3~D<!#3~%;!#3~nSO4S?r!4J\$!#3~%M!s2&Q1pQ!sA+!#3~8!+a0;3!+a0S3!+a0?3!+a0;!t8$!+Nd&;!#3~9!sJ%1op!#fg%!$4G$g!#3~9!+aB;!sn'cp!-wv$L!sd<h!s@<!#3~>S!#3~;Sp+01_!#3~$[!#3~3Q!#3~3Q!#3~~!#3~i!~E~!~ET!s/5!~W1[!~W&W!~W1S!/&D$!~W$GfC!~WQQ!~Q$\!~WE=!~W&<!~WoTO4S?sO1f\!~W+N!s2&!~W$!sA'!~W9T!~W<T!~WTT!~W@T!~W<T!~W%@p+02<!~W:!sJ&0p!+r;%!$3[$h!~W:T!~W<!sn%!$H]$4!~W:T!~W<T!~WCT!~W<Tp+01`!~W%\!~W4R!~W4R!~W~!~Wi!#?OQCfK!#?O-!,_-+fK!#?O'Cp+03!,_,53BQ33fJ!#?O~!#?Ob!#3m0]!#3m%Y!#3m0U!-R{$2Q37fIfE!#3mP!#~X$^!#3mD?!#3m%>!#3mnVO4S?tO1f^!#3m'P!s2&Q1pQ!sA+!#3m8!+aL;3!+aLS3!+aL?3!+aL;!t8$!+Sh&>!#3m9!sJ&2p!#ej%!$w;'f!t:<g!sn=1fp+026!#3m9!+aa;3!+aaB3V!#3m;Vp+01b!#3m$^!#3m3T!#3m3T!#3m~!#3ma!~=~!~=T!~F:^!~F&Z!~F1V!//Y$!~F$JfFfB!~FOT!~@$_!~FE@!~F&?!~FoWO4S?u!4b<$!~F&Q!s2&!~F$!sA'!~F9!+zi;3!+ziS3!+zi?3!+zi;!t8$!+_5&!2sT9!sJ'3p!,3y%!$2'$k!~F:!+zx;!sn&!+p}$!3R+93!+z~;3!+z~B3W!~F<Wp+01c!~F%_!~F4U!~F4U!~F~!~Fa!#?,QGfO!#?,-!,XE+fO!#?,'Gp!$oE%!#?,2FQ33fN!#?,~!#?,Y!#3\0`!#3\%\!#3\0X!-Y$$2Q37!$1F$!#3\N!#}9$a!#3\DB!#3\%A!#3\nYO4S?vO1fa!#3\'S!s2&Q1pQ!sA+!#3\8Y!#3\;Y!#3\SY!#3\?Y!#3\;Y!#38$Ep!,@W$e!sJ>5p!#dm&!$rz&f!t:<g!sn=!$2&$9!#3\9Y!#3\;Y!#3\BY!#3\;Yp!1Qr$p+01a!#3\3W!#3\3W!#3\~!#3\Y!~5~!~5ba!~5&]!~51Y!-VB$!~5$M!#J5%!~5LW!~/$b!~5EC!~5&B!~5oZO4S?wO1fb!~5+T!s2&!~5$!sA'!~59Z!~5<Z!~5TZ!~5@Z!~5<Z!}i%Fp!-0z$e!sJ>6p!,2]&2p!/x[$f!t:<g!sn=!$1>$:!~5:Z!~5<Z!~5CZ!~5<Zp+01f!~5%b!~54X!~54X!~5~!~5Y!#>cQKfS!#>c-!,R-+fS!#>c'Kp+03!,R,53JQ33fR!#>c~!#>cP!#3K0c!#3K%_!#3K0[!-}?$2Q37!$/n$fC!#3KL!#{r$d!#3KDE!#3K%D!#3Kn\O4S?xO1fd!#3K'V!s2&Q1pQ!sA+!#3K8\!#3K;\!#3KS\!#3K?\!#3K;\!#3#$Hp!+il$e!sJ>8p!#cp&!#cV$!#3K9\!#3K;!sn%!$0R$<!#3K9\!#3K;\!#3KB\!#3K;\p+01h!#3K$d!#3K3Z!#3K3Z!#3K~!#3KQ!}|~!}|Yd!}|&`!}|1\!-\7$!}|$P!#IZ'!}|JZ!}v$e!}|EF!}|&E!}|o]O4S?yO1fe!}|+W!s2&!}|$!sA'!}|9]!}|<]!}|T]!}|@]!}|<]!}X%Ip!+tr$e!sJ>9p!,K\&5p!-Gu$f!t:<g!sn=!$/f$!2e;9!sd%h!s@<!}|?]!}|<]p+01i!}|%e!}|4[!}|4[!}|~!}|Q!#>AQOf!,iI-3!2uE+f!,iH'3!{t$!2uD53NQ33fV!#>A~!#>AG!#3:0f!#3:%b!#3:0^!/&6$2Q37!$->$fFfB!#3:J!#zS$g!#3:DH!#3:%G!#3:n_O4S?z!52C$!#3:%Y!s2&Q1pQ!sA+!#3:8_!#3:;_!#3:S_!#3:?_!#3:;_!~n%Kp+02G!#3:9!sJ&;p!#bs&!$mx&f!t:<g!sn=!$-z$?!#3:9_!#3:;_!#3:B_!#3:;_p+01k!#3:$g!#3:3]!#3:3]!#3:~!#3:I!}k~!}kPg!}k&c!}k1_!/#M$!}k$S!#I#,!}kH]!}e$h!}kEI!}k&H!}ko`O4S?{O1fh!}k+Z!s2&!}k$!sA'!}k9`!}k<`!}kT`!}k@`!}k<`!}G%Lp!+eO$e!sJ><p!,Mt&8p!,xO$f!t:<g!sn>0p!-a1$L!sd<h!s@<!}k?`!}k<`p+01l!}k%h!}k4^!}k4^!}k~!}kI!#=wQS!$@+$!#=w&!2n'+f[!#=w'!v$$!2n&53RQ33fZ!#=w~!#=w>!#3%0i!#3%%e!#3%0a!-S&$2Q37!$+f$!#aQ%!#3%G!#y4$j!#3%DK!#3%%J!#3%nbO4S?|O1fj!#3%'\!s2&Q1pQ!sA+!#3%8b!#3%;b!#3%Sb!#3%?b!#3%;b!}m%Np!,Au$e!sJ>>p!#av&!$kK&f!t:<g!sn>2p+02B!#3%9b!#3%;b!#3%Bb!#3%;bp+01n!#3%$j!#3%3`!#3%3`!#3%~!#3%A!}Z~!}ZGj!}Z&f!}Z1b!/+7$!}Z$V!#HL/!}ZF`!}T$k!}ZEL!}Z&K!}ZocO4S?}!5Lt$!}Z&]!s2&!}Z$!sA'!}Z9c!}Z<c!}ZTc!}Z@c!}Z<c!|F%Op+02!2VQ9!sJ'?p!,K&&;p+027!}Z:c!}Z<!sn&3p!-x/$L!sd<h!s@<!}Z?c!}Z<cp+01o!}Z%k!}Z4a!}Z4a!}Z~!}ZA!#=UQWf!/Bk-3!,l2+f!/Bj'3Wp+03!,l153VQ33f^!#=U~!#=U5!~p1l!~p&h!~p1d!-XB$!~p$XfT!#`T,!~pF!#wm$m!~pEN!~p&M!~poeO4S?~O1fm!~p+_!s2&!~p$!sA'!~p9e!~p<e!~pTe!~p@e!~p<e!}\%Qp!+bF$e!sJ>Ap!#`y&!$hv&f!t:<g!sn>5p+02E!~p:e!~p<e!~pCe!~p<ep!1:h$p+01m!~p4c!~p4c!~p~!~p;!}I~!}I>m!}I&i!}I1e!-Ux$!}I$Y!#Gq0!}IEc!}C$n!}IEO!}I&N!}IofO4S@0O1fn!}I+`!s2&Q1pQ!sA+!}I9f!}I<f!}ITf!}I@f!}I<f!|5%Rp!,<J$e!sJ>Bp!,|N&>p!-5f$f!t:<g!sn>6p+02!2O69!sd%h!s@<!}I?f!}I<!+</$!}I%n!}I4d!}I4d!}I~!}I9!#=3Q[fc!#=3-!2_$+fc!#=3'[p!$>T%!#=32ZQ33fb!#=3~!#=3+!~_1o!~_&k!~_1g!-z%$!~_$[fW!#_W-!~_E!#vN$p!~_EQ!~_&P!~_ohO4S@1O1fp!~_+b!s2&!~_$!sA'!~_9!+YN;3!+YNS3!+YN?3!+YN;!t8$!+ES&!+YN9!sJ'Dp!#_|&@p!$fI$f!t:<g!sn>8p!-\r$L!sd<h!s@<!~_?!+Yp;3hp!15G$p+020!~_4f!~_4f!~_~!~_3!}8~!}85p!}8&l!}81h!0Er$!}8$\!#G>0Q38f<!}8@!&f+$q!}8ER!}8&Q!}8oiO4S@2O1fq!}8+c!s2&!}8$!sA'!}89!+lZ;3!+lZS3!+lZ?3!+lZ;!t8$!+Oj&!+lZ9!sJ'Ep!'RY&Ap!/'C$f!t:<g!sn>9p!-YR$L!sd<h!s@<!}8?!+l`;3ip!0kQ$p+021!}84g!}84g!}8~!}81!#<iQ_!#{G$!#<i&!2WK+fg!#<i'_p!$1e%!#<i2^Q33ff!#<i~!~N2r!~N&n!~N1j!-~3$!~N$^fZ!#^Z-Q38f>!~N@!#u/$s!~NET!~N&S!~NokO4S@3O1fs!~N+e!s2&!~N$!sA'!~N9k!~N<k!~NTk!~N@k!~N<k!}:%Wp+02S!~N:!sJ&Gp!#_#&!$ct&f!t:<g!sn>;p!-rs$L!sd<h!s@<!~N?k!~N<kp!1:`$p+023!~N4i!~N4i!~N~!~N'!}#~!}#+s!}#&o!}#1k!-{f$!}#$_!#Fc0Q38f?f;!}#>i!|y$t!}#EU!}#&T!}#olO4S@!6&o%!}#&f!s2&!}#$!sA'!}#9l!}#<l!}#Tl!}#@l!}#<l!{k%Xp+02!2@=9!sJ'Hp!'Gd&Dp!-Mx$f!t:<g!sn><p+02!2@F9!sd%h!s@<!}#?l!}#<lp!16<$p+024!}#4j!}#4j!}#~!}#%!#<GQc!#oD$!#<G&!2On+fk!#<G'!{D$!2Om53bQ33fj!#<Gv!~=1u!~=&q!~=1m!08W$!~=$af]!#]]-Q38fAf=!~=>!#sh$v!~=EW!~=&V!~=onO4S@5O1fv!~=+h!s2&!~=$!sA'!~=9n!~=<n!~=Tn!~=@n!~=<n!}%%Zp!,0a$e!sJ>Jp!#^&&!$aG&f!t:<g!sn>>p+02N!~=:n!~=<n!~=Cn!~=<np+02:!~=%6!~=4l!~=4l!~=~!|n~v!|n&r!|n1n!/'W$!|n$b!#F00Q38fBf>!|n>l!|h$w!s+$:!|n?X!|n&W!|nooO4S@6O1fw!|n+i!s2&!|n$!sA'!|n9o!|n<o!|nTo!|n@o!|n<o!{Z%[p+02!29$9!sJ'Kp!+za&Gp+02!2949!t:%g!sn>?p!-z4$L!sd<h!s@<!|n?o!|n<op!18I$p+027!|n4m!|n4m!|n|!#;}Qgfo!#;}-!2H6+fo!#;}'!u$$!2H553fQ33fn!#;}m!~+1x!~+&t!~+1p!0;w$!~+$df`!#\`-Q38fDf@!~+>!#rI$y!s+$<!~+?Z!~+&Y!~+n41O4S@7!5vj$!~+&k!s2&!~+$!sA'!~+841!~+;41!~+S41!~+?!t8%d!t8;!+/\&!1[-9!sJ'Mp!#],&!$^r&f!t:<g!sn>Ap+02!1[@9!sd%h!s@<!~+>41!~+;41p!0`@$p+029!~+4o!~+4o!~+v!|]uy!|]&u!|]1q!/$5$!|]$e!#EU0Q38fEfA!|]>o!|W$z!s+$=f9!|]=[!|]&Z!|]o2O4S@8O1fz!|]+l!s2&!|]$!sA'!|]9!1dH;4!1dHS42!|]@2!|]<2!{I%^p!,lF$e!sJ>Np!'Sj&Jp!/k$$f!t:<g!sn>Bp!/78$L!sd<h!s@<!|]?!1dw;42p!0\&$p+02:!|]340!|]3!s8&!|]o!#;[Qk!#aH$!#;[&!'>~,s!#;['kp!#nz%!#;[2jQ33fr!#;[d!}s1{!}s&w!}s1s!0\`$!}s$gfc!#[c-Q38fGfC!}s=41!}m$|!s+$?f;!}s=]!}s&\!}so4O4S@9O1f|!}s+n!s2&!}s$!sA'!}s9!21+;4!21+S4!21+?4!21+;!t8$!,C9&!1]&9!sJ'Pp!#\0&!$\E&f!t:<g!sn>Dp!/-O$L!sd<h!s@<!}s?4!}s<!tE$@!}s%<!}s42!}s42!}sn!|Ll|!|L&x!|L1t!0:q$!|L$h!#Dz0Q38fHfD!|L>!uP$!5l;$f@f<f8!|L;^!|L&]!|Lo5O4S@:!5md$!|L&o!s2&!|L$!sA'!|L9!1f3;4!1f3S45!|L@5!|L<5!{8%ap+02!1W{9!sJ'Qp!,L[&Mp!-LD$f!t:<g!sn>Ep+02!1X594!1fb;4!1fbB4!1fb;4!|E$A!|L%=!|L43!|L43!|Ll!#;9Qo!#VS$!#;9&!'8n,w!#;9'op+03!'8n53nQ33fv!#;9[!}b1~!}b&z!}b1v!0^u$!}b$jff!#Zf-Q38fJfF!}b>4!vf$!5x%&fBf>f:!}e;`!}e&_!}eo7O4S@;!vL$1@!}h'4!s5-!}k$!sG-!}n9!24y;4!24yS4!24y?4!24y;!t8$+02cp!-Y[$e!sJ>Sp!#[?&!$Y|&f!t:<g!sn>Gp!/C+$L!sd<h!s@<!}n?7!}n<7p!1'J$p+02?!}n45!}n45!}nf!|Gb!yP$!|J&{!|J1w!0Z~$!|J$k!#DV0Q38fKfG!|J>5!|J'!'Z}$C!#DY%!|J8a!|J&`!|Jo8O4S@<!|%%A!|J+2!s5,!|J$!sG-!|J9!2/x;4!2/xS4!2/x?4!2/x;!t8$!-=Y&!1Z'9!sJ'Tp!,`~&Pp!-:n$f!t:<g!sn>Hp+02!1Z=94!208;4!208B48!|J<8p!1#@$p+02@!|J46!|J46!|Jd!#;2P43f{!#;2,4!'2y,{!#;2&43p!#ac%!#;2142Q33fz!#;2R!}`4B!}`&}!}`1y!0-O$!}`$mfi!#Z/-Q38fMfI!}`>7!}`'C!}`$!$x\$9!}`9c!}`&b!}`o:O4S@=!}?%C!}`+4!s5,!}`$!sG-!}`9!1V3;4!1V3S4:!}`@:!}`<:!|L%fp!-Dr$e!sJ>!+-v%!$Wm,f!t:<g!sn>Jp+02!2#x94!1Vb;4!1VbB4!1Vb;4:p!0QT$p+02B!}`48!}`48!}`^!|9]C!|9&~!|91z!0]6$!|9$n!#DA0Q38fN!7wr&!|988!|9'!'TX$F!#DA&!|97d!|9&c!|9o;O4S@>!{p%D!|9+5!s5,!|9$!sG-!|99!20s;4!20sS4!20s?4!20s;!t8$!-=D&!1zk9!sJ'Wp!,u4&Sp+02!1zw94!21,;!sn'Kp+02!1z}94!213;4!213B4;!|9<;p!1%@$p+02C!|949!|949!|9\!#:kQ7!#JP&!#:n'!',2+!sA%!#:q&7p!#W\%!#:q26Q33f~!#:qI!}U4E!}U%p+01A!}X1|fx!6n^'pfl!#YY-Q38fPfL!}X>:!}X'F!}X$!$u{%f8!}X7f!}X&e!}Xo=O4S@?!}7%F!}X+7!s5,!}X$!sG-!}X9!1X#;4!1X#S4=!}X@=!}X<=!|D%ip+02!1JO9!sJ'Yp!#Z2&!$Ug&f!t:<g!sn>Mp!/'9$L!sd<h!s@<!}X?!1XV;4=p!0T3$p+02E!}X4;!}X4;!}XV!|'TF!|',B!|'1}fyfu!|'&q!#Cr0Q38fQfM!|'>;!|''!'N?$!%=P&!82d&5!|'/g!|'&f!|'o>O4S@@!{b%G!|'+8!s5,!|'$!sG-!|'9!1S7;4!1S7S4>!|'@>!|'<>!zo%jp!-E0$e!sJ>Zp+02bp!#Cz&!1|'94!1S`;!sn'Np+02!1|194!1Sf;4!1SfB4!1Sf;4>p!0PK$p+02F!|'4<!|'4<!|'T!#:UQ;!#@x'!#:U&8!#:U/!/]d'!sP$4!'#O54:Q33p+01C!#:X@!}J4H!}J,D!}J0p+01@!0P=$!}M$sfo!#X}-Q38fSfO!}M>=!}M'I!}M$!%S|&!254%f7!}M/i!}M&h!}Mo@O4S@A!}+%I!}M+:!s5,!}M$!sG-!}M9!1xM;4!1xMS4!1xM?4!1xM;!t8$+02lp+02!1LM9!sJ'\p!#YJ&!$Sj&f!t:<g!sn>Pp!/?+$L!sd<h!s@<!}M?@!}M<@p!0s6$p+02H!}M4>!}M4>!}MN!{uKI!{u,E!{u4Af|!6d/'t!#CK0Q38fTfP!{u>>!{u'!'H/$!%:H'!{u&8f4!{u,j!{u&i!{uoAO4S@B!{T%!+MU'!#4%$!+MX+!sG/!{u9!1U#;4!1U#S4A!{u@A!{u<A!za%mp+02!1Gb9!sJ']p+02ep!#CS&!1Gn94!1UP;!sn'Qp!-yz$L!sd<h!s@<!{u?!1UV;4Ap+02M!{u%I!{u4?!{u4?!{uL!#:<Q?p!5fX%!#:<'<!#:</!5h`'!sP$4!&yr54>!#:<%G!#:<7!}<4K!}<,G!}<4C!0V1$!}<$vfr!#X=-Q38fVfR!}<>@!}<'!+H#$!%PR'!}<&:f6!}<,l!}<&k!}<oCO4S@C!|s%!+H&'4=!s5,!}<$!sG-!}<9!1y?;4!1y?S4!1y??4!1y?;!t8$!+5?&!1ko9!sJ'_p!#Xb&!$Qp&f!t:<g!sn>Sp+02!1l%94!1yW;4!1yWB4C!}<<Cp!0tk$p+02K!}<4A!}<4A!}<F!{dBL!{d,H!{d4Dp!#Bv$!{g&w!#Bv0Q38fWfS!{g>A!{g'!'Az$!%7C'!{g&;f7f3!{g'!+Ph%3!+Phn4DO4S@D!{F%!+D='4>!s5,!{g$!sG-!{g9!+Pq;4!+PqS4!+Pq?4!+Pq;!t8$+030p!+T+$e!sJ=!$:u$hp!#B~&!+Pq94!+Pq;!sn'Tp!/5@$L!sd<h!s@<!{g?!+Pq;4Dp+02!+Pq$2!+Pq34!+Pq34!+PqD!#9uQC!#5r'!#9u&@!#9u/!2;D'!sP$4!&t@54B!#9u%K!#9u-!}-4N!}-,J!}-4Fp!+qo&!}-$yfu!#WO-Q38fYfU!}->C!}-'!+@V$!%M-'!}-&=f9f5!}-'o!}-&n!}-oFO4S@E!|e%!+@Y'4@!s5,!}-$!sG-!}-9!1Eu;4!1EuS4F!}-@F!}-<F!}-%2p!+Gt$e!sJ=!#WF$jp!$O|,f!t:<g!sn>Vp+02!1l}94!1FL;4!1FLB4!1FL;4Fp+02R!}-%N!}-4D!}-4D!}->!{V9O!{V,K!{V4Gp!0gH&!{V$z!#BI0Q38fZfV!{V>D!{V'!';p$!%4A'!{V&!$9%$2!{V$4!+I-%3!+I-n4GO4S@F!{5%!+<l'4A!s5,!{V$!sG-!{V9!+I7;4!+I7S4!+I7?4!+I7;!t8$!+6_&!+I79!sJ&!$9?$kp!#BQ&!+I794!+I7;!sn'Wp+02!+I794!+I7;4!+I7B4!+I7;4Gp!0v\$p+02!+I734!+I734!+I7<!#9VQG!y%+!#9V&D!#9V/P!#9V'Gp+04!&ni54F!#9V%O!#9V$!|u1Q!|u,M!|u4Ip!/1l&!1&O%!#s-$!#V[+Q38f\fX!|x>F!|x'!+90$!%Ie'!|x&!$Md$4!|x%2!|x%41!|xoIO4S@G!|W%!+93'!#=M$!+96+!sG/!|x9!1GP;4!1GPS4!1GP?4!1GP;!t8$+0!ws$31!|x:!sJ%!#VR$mp!$N3,f!t:<g!sn>Yp+02!1:{94!1Gh;4!1GhB4!1Gh;4Ip+02U!|x%Q!|x4G!|x4G!|x6!{H0R!{H,N!{H4Jp!#At'!{H&}!#At0Q38f]fY!{H>G!{H'!'5l$!%1E'!{H&!$7?%!{H%!+AR%42Q3;f1!{H32of1p!8dAi!,-M$1!8?G,!|E+1!|EGJO4S@H!{|%!+6F'4D!s5,!|E$!sG-!|E9!+BX;4!+BXS4!+BX?4!+BX;!t8$+036p!+Ek$e!sJ=!$8R$np!#By&!+BX94!+BX;!sn'Zp+02!+BX94!+BX;4!+BXB4!+BX;4Jp+02!+BX$2!+BX34Hf1!|E2!s8%!,-S$!/I#/!#:>QKp!5E<%!#:>'H!#:>/T!#:>'Kp!#8]%!#:>2J!#:>%S!#:>$!}n'T!}n,P!}n4Lp!5Ec&!+2i%p!#ro&!#Vq+Q38f_f[!}q>I!}q'!+2o$!%GQ'!}q&!$Ln%!}q%5!}q&4Q3;f3!}q0;ZQ?b!t|,Q!t|4Mp!#<;'!t|,A!#<;0Q38f`f\!t|>J!t|'!'&_$!%%@'!t|&!$0C%!t|%!+4m%45Q3;f4!t|,Q?b!#3p%5!#3pfS@I!#3s+5!#3s6!0}~F4NO4S@J!#3R$W!#3s'H!s5,Q1pQ!sG/!#3s8!+%|;4!+%|S4!+%|?4!+%|;!t8$+03:p!+,7$e!sJ=2j!#P5'!$EQ&f!t:<g!sn>^p+02!+%|94!+%|;4!+%|B4!+%|;4Np+02!+%|$2!+%|34Lf5!#3s1!s8%!#3s$!9$5,S@K!#3vSOp!54l%!#3v'L!#3v/X!#3v'!{n$!&_y2S@L!u7$Q33f1O7!,Ru$i303ms3pB0130!u/$q!{<,4!{<74!{<GMO4S@M!zs%!+24'!#IG$!+27+!sG/!{<9!+>5;4!+>5S4!+>5?4!+>5;!t8$+039p!+AH$e!sJ=2ip!-,D&ep+02!+>594!+>5;!sn']p+02!+>594!+>5;4!+>5B4!+>5;4Mp+02!+>5$2!+>534Kf4!{<2!s8%!{<%4O!#EU1@IQ@!5?L2!z:,!#8{+S!#8{3!{H$Kp!5;}$!#8{&Cf~!#X4-Q38fbf^!#8{=L!#8{&!+,^$!%FE'!#8{%!$Lt%!#8{$8!#8{%7Q3;f6!#:y,7!9'-$7p!#Eko8!|`78!|`GQO4S@N!|?%Z!|`+K!s5,!|`$!sG-!|`9!'zy;4!'zyS4!'zy?4!'zy;!t8$+03=!|e$!|`:!'{E%m!#O[&!$C\'f!t:<g!sn>a!#PF$!|`9!'zy;4!'zyB4!'zy;4Q!~#$!|`%!'zy34Of8!|`2!s8%!|`%8!|^1!yQ%9!yQ79!yQGRO4S@O!y0%!'tF'4L!s5,!yQ$!sG-!yQ9R!yQ<R!yQTR!yQ@R!yQ<R!yQ%>p!+<0$e!sJ=2n!#Lg&!$A&'f!t:<g!sn>b!#MR$!yQ9R!yQ<R!yQCR!yQ<Rp+02^!yQ%Z!yQ4Pf9!yQ2!s8%!yQ%9O!#L:XSp!502%!#?B'P!#?B/\!#?B'!tq$!&aD54R!#8'/W!#8'3S!#80+!#8'+G!#803Q38fffb!#8-=P!#8-&!&vv$!${g'!#8-%!$+g%!#8-$!'}|%4;Q3;f:!#8-1!|g%;!|g7<!|gGUO4S@P!|F%!'eg'!#C,$!'ej+!sG/!|g9U!|g<U!|gTU!|g@U!|g<U!|g%Ap+03=!|g:!sJ&1!#AE&!$7M'f!t:<g!sn=2e!#B0$!|g9U!|g<U!|gCU!|g<Up+02a!|g%]!|g4Sf<!|g2!s8%!|g%<!#78/!y:$=!y:GVO4S@Q!xq%!'`['4P!s5,!y:$!sG-!y:9!'l%;4!'l%S4!'l%?4!'l%;!t8$!,a:%3!'l%9!sJ'2p!#Oo%!#\@$!'l%94!'l%;!sn&2fp+03!'l%94!'l%;4!'l%B4!'l%;4Vp+02!'l%$2!'l%34Tf=!y:2!s8%!y:%=!#6yWWp!4{N%!#6y'T!#6y/`!#6y'Wp+04!&Zh54V!#6y/[!#6y3W!#6~+!#6y+K!#6~6Q38fjff!#6|=T!#6|&!&eP$!$nL'!#6|%!#yD%!#6|$!'j:%4?Q3;f>!#6|2!|S$?!|SGXO4S@R!|2%!']R'4R!s5,!|S$!sG-!|S9X!|S<X!|STX!|S@X!|S<X!|/%Dp+03!7Q19!sJ'!s'$<p!$47,f!t:<g!sn=2hp!+WD$L!sd<h!s@<!|S?X!|S<Xp+02d!|S%`!|S4Wf@!|S2!s8%!|S%@!#6e,!sX'XfA!sX2!s8%!sX%A!}'V[p!4i_%!}'+X!}'0!5LC'!sP$4!&N`54Z!}'0_!}'4[!}0,!}',O!}0:Q38fnfj!}->X!}-'!'P0$!$xV'!}-&!$'N%!}-%D!}-&CQ3;fB!}-3!vt'ZfC!vt2[fD!vt+D!wL+!sD'\fE!sD+!2FxS4_p!4RW%!w8+\!w80h!w8+_!tk$!w86^!w80c!w84_!w=,!w8,S!w==Q38frfn!w;>\!w;'!&<=$!$KV'!w;&!#VW%!w;%!'=3%4GQ3;fF!w;3!vc'^fG!vc+H!t&$2BfIp+01kf5f1f0fAf9!0#c-4bp+04]O2S@SO!/0p%!sU$Q@SO3S@TeS@UQ@T!0#f-4_O2S@VO1S@WQ!0#f'@VO1O2S@X!0#f>4d!#ab$Y!sm+Z!0#c+!s<+Q!0#c'!sO-[Q@Y!0#c/4_Q@Y!sS+@!|X$_!0#c%@\!0#c>4eO4S@]O1S@^p+04`O2S@!-L/$!-QP]>SQ!/PuB51O4S@`O1S@!wC$l!/Pu%4l!-LE;!sO$2:f<p+04P!/Px~!/Px9!xm%@WQ@XQ@ZQ@\Q!vId!-LAW;!/J]+??O3S@bO3S@c!/JJ$@d!-Lq5@c!-LGS:!-gH1!-LL%@e!-gq$!sB3CO4!-h'4kf:Q?F!/Id{?R!-dKC!/Hj-!/Hg=pQ!/a[$S@f!-IRiKO3S@g!-gl2!-Fn$>lO2Q>rO3S@h!-gte!-M/C!-vg$!/c%,@i!u\`@h!-fYO!-v\~!-v\5!ti/!-I%~!-I%Y?^!-f7'8O2S@jQ1E!2/$$6O!-f:2!/Cz$3!/Cz$S@kQ!-ey/!sl$7!sl%l!06]0!-H4~!-H421IQ1Jp!3Bf%!#:,$lQ@aO2Q@a!#7y'!-f&B!sf$Q1pQ@`O1!#80$J!#85%!-f/<C!x,$!#8:wO9!1xY$4afI!#B6%bp+01kO2O3g041K!#Az%!uf$^O2S@!3f]$!#?8/!sC,n!#?8-lQ@nO3S@oeQ@o!#?5/`O2S@pO!:Y\,@pO1O2Q1wQ!#=7'!#>e,!s9,!#>8$_Q@^!#>X0`Q@^!sF-!sV%!:Y=@p+04f!#D9&aO!29n$!-hvl!#:o3g00a8S@q!s1&a!sH$!:9P'@rQ><O3Q>>!-{aN>@!-_F-!-_u=!#:a&6Q?A!#:GM!#6oB>J!-wh-!#52AM!#6@~!#6@5!-aV:WQ!/q?Z!#6-4!xd6!-Vi$1!$'@&!/p4&!0_u$!-j<+`Q?:Q!/o_hf!/,I=!#KB$!}|%52p+04m!#KJ%2;!#4$$+04Q!#4$9!#3J$!#4$x!:i~'!tn%!#Nx,lO1Q@mO3!#M@$l!2C`&Q1T!#M_+aO2S@s!sc6!7?9'4!#Ob$O2O3S@tO2S@uO!2E2,0!su0bO2S@vp!4_a%@wO3i311zpB0131!2E/'1m!sf+Q1TQ@vf0O2Q@wO!$-n$1!#5k&TQ@s!tZ%2S@xO2Q@uf0O6!t|'!#Qf&aQ@tO3O2S@yg042b!s:+!2FZ'Q@yQ@xO3g0446!#7F%e!tt+z!u\$fL!sx,b!v%0n!v%+e!#5f$2O3O3S@{Q!:km&!sL&!vo%3S@|!#Qk-@v!wG%!t:$}Q2}p!+wx'p!--<&!--7$p!0\c'p!$<P0p!$<J4!%x<+p!$4l%4M!xN&@w!v}0!#SC3cO2S@~!tc%oO2SA0!sJ'f0O2SA1!wN3a!ur/SA2!#:;-nQA2O3SA3eSA4QA3!#:>/bO2SA5O1SA!:h>'lQ!s7%7O2SA8!#RP?gO4O1SA9!sp+:!#:i+!s<+!#RP+!sO-;QA9!#:v0bQA9!sS+A!}h$b!#RP%A<!#:y?h!tT%=!vX'A>!t>$!0Lwu!0B\/!#9#>?\Q>J!#J[+!-hV%!0@^%A?O3SA@!#9C'!0>kU!yP'!0KX&Tf0Q=qO!0kF$!#6D1!0Is$=!yt+51O2SAA!ye$!/xA~!~c&@{O2SABf0O6f2!{f1cf0Q1G!$]:$31Q!z\%A6QA8QA:QA<Q!x8d!#I7D!#@H'@b!-y;-@d!#S_-SACQ!-y'Hjf9Q>h!/vRG>C!#@`/!/=I-!-y&f!-x6<?IQ!-wa$!#QUZpQ!/Hic!-w1-!s+&nQ>sO3SADQ2U!#SHK!-tlD!-t%D!-sTKmQ2SQAD!#QA5!/8TwB!#Q9I!#6p%f8!#Q#$DQ1@f7f8!#6]%f9!s9+6!04@'f;!/n:$!5wP%!sF$8Q1E!0J|$!/Y8+2O2O3!#QX26f7O2SAEQ?`!#QXK!/8B[!s+$!#QL/=O2SAF!#9+%o!#bn<4O4SAGO1SAHO2SAIQAH!#Qt$o!/Y6E=QAA!#Ql$Sp+04[!/Y-~!/Y-9!#62$g045WSAJp!#Cn&cfLp+04e!#>q%hQ@{O1SAKp+04Jf8f4!#6FvQ1!05S@!/$V?U!/I'/!0M,Ecf0f0!yq$125f!/qz$O!:yO$!w1y!#:4$AB!tL%QA1Q!&4V&31SAL!#:T+AL!#:D~!#:D<1@Q!#9y@!#RS%4Q!/3s%!#9Y'!00{-AM!#:%3?Q!/>E/!#9oO!/1oD!/0~m!/,8%Y!/mk$!/11k{Q2SQ?W!sr&SAN!su`?WQ!0Gw1>HO2SAO!//>&CO2SAP!u2+SAQ!v?a0Q2SQA!/1B'AR!#:hHA@!tv$!/R='!/0x+!#e4~!#e4Z!/-S35!#:@,!/-P%cQ=zf8O2SASQ1c!sP$f:!#:}$SAT!/lA%9O2SAU!#:d&Q@l!#Ga$6!$CB$!#:h~!#e<5AFQ!#:2U!#Ok$!#:7D!/L%~!#:7$!;26&=QAKO2O1g0476Q@{O1O6p+04AO<Q;Zg000NSAVg048NSAW!#Q0+aO2!#TF+O2SAXQAV!#LH&l!15Y$!;BL0!#UT+c!#UT/!&lw'4f!t#&O3!#@x$O3i321npB0132!#T&6lQAWQA5!so,O2SAYO1SAZ!tL,f0!#Mo$!#Kk+g048eSA[!#Qd&!sS-Q1TQ@~!#Tg%O2SA\!#[F&g049PSA]Q1JQ1EQA7Q!s2$!#U:'^!sV%_QA\O3g049mSA!#_\'D!~%%1@f!-t/$A!s9-!t&%:RSAa!|7&1f0O3O1i331y!u-$!-u`$AQAZQA_g04;0SAb!w6$!|y+l!s%$!t--!s1,AV!#Vf&!w^$!%,'%AQAY!st&USAcQAV!s%&!sz'g04<;!t#'l!s=&!uv'!tr$2O2i341m!tr$4!wm%g04<[QA5QA7!tD&A7!yA+oO1QA^QAb!s>$!t9+k!u/0l!t6+!#?+$012Ag04=Bp!+{/&!1,:%!wl'<OBO<SAdQA\QA\!tD'\O2O<!#>#$g04=oSAe!#EX%0O2SAf!;F<,!s<'!x~']!sO/g!s0%!1+J/0!1H3%!sU%g!1D,$!xm$h!sd,!zK$i!sH$e!yK&!}&'p+04eO2O!vc$SAjO2SAk!t_/QAj!t]1!s7$SAlQAj!tY,QAj!tW0l!tW-m!wq+!tD0f!tD$1!sJ%n!wD$!#[g=k!#Z9$o!s`&SAp!#[g,!s<'!}C'W!s9,SAqQAo!#[g0fQAo!ty,q!sP%!t{&r!#[g?l!#ob&gO2SAs!t;$!0PEe!/BlE!s%$!0N_;fO1SAtO2SAu!/Q%,?O3SAvO3SAw!/QM7!sS,g!/R12@q!s+$rQ>;O3SAx!/y>,=O3!s$'SAy!t#8!sd,_O3!t%3Ax!0Q<%!0Q9&Az!/S65!so3bO3Q>`!s[-{!s[&!s/,z!v><At!#76$|QAy!0l+3!td&|QAw!0R89!s$'!#G]7>D!#GK'!s+/!0Q^$<O2SA}!092/!0kz-<!#GK-!#t+2Bf5!s1'hf<!sw&;O2SA~!sU$3!#I$1<!s6'i!s~1O!0Ri~!0Ri;BQ!0Ra%B0!085,3Q!098$SB1!#HC'!$0uDB0!#E&&7SB2!#\;;u!srH!tG'SB3!#]PG!v8P!/sJ9?O6SB4!#R;C!#Ki'!0<f/CO1SB5!vT%6!sA&3mO2SB7O3SB8!v:+!wuXB8Q2SQ2R!wUH!tr%!sS+!v^~!v^1@O6SB9!u?B7Q>J!/TH+!v,Z?Y!v,1!t_:AO6SB:O!/ukbB6!xb$!1,lJ!}EX!/vv$Y!xNH!ut%!$7u,!uTa1!#ep3l!#S{%n!#S{K!#SND!#RXD!#R'J!}9/=l!#pz&nQ?YO3SB;!#R97!#R?|i355__x11pB0135i36!s5$!#\;$!/?a$!#R]&B012gi374__p!#F{$7!#?BS!#f{':!-|-$!#fH$f:!#f{&<Q!/[3$!0tf%>!#J?&!#R~$<O2SB<!#D>,B<!#D>,f1!#D='!se&!$#9&=!0u3$!s[%f5!sZ$!$Uc%!sG%<Q1Ef4f5O!43^&IQ1J!tp%cf7!$fQ$!sQ-Q1Ef6!#U',7!#U',;!s[%!sx$=f!9P@$!#T}$<!sj+!#UE$Q1Tf;!$gU%!30oP!#U6k3!sb$36!#UB-!s+$g!s>$!%>i%!9T6$JO3SB=!#J^+AO2SB>!#I5%!#HD054O2O1SB?f?O2SB@O2SBA!#G=$53!#ix<8O4O1SBBO2SBCf?QBBQB!/{t$53!$<f>A!#xz+5O2SBD!#Rg&=f<f>f@p!#V|&Wp+04_!#W%9I!|[$6i38!1Kd&5pB2138!#Vc,7!#W%D38i39!sh'6!s8$9i3:3z!;aP$3:i3;3H!s3&;i3<3z!;aY$3<i3=3H!s3&!#Wi$!#Wu/!1Go%!#Ww+mQ1=Q@|O2SBEg04>Q!$+j7BFO6Q!#kW5Q@}Q@|p!#kM~!~t9!/}~B4!$;>A?A!#fv0SBG!#fyCN!#;<|!1B-+BHQ?CO7SBI!#h7C!#xU~!#xU1!#o6$?\!#9M3!0BNz2]!#6A+3!#5t$SBJ!#5u%6O2SBKQ1cf7Q1E!#xR$O2SBL!#5{%!sS$M!#7M%TQ?E!0Q^$!#5]i!00a$p+02=!#7O$!#3[<!#cD'p!$IA&Sp!0Br~!0Br8;ZQAVQ!#bJ%cQ1TQA0!#]m'!#rT+2!}t'[!sL,AZO2SBN!sK$!s<-_O2SBO!s<%!#`>+c!#]$/c!s=&Aa!$@p$0O2O!#>_$!#`#&BNQBOQAc!xm61T!#_}9!s1/T!yB'A!#__$?!$=W$!s1$U!$Pk$0O2O4!uV&!#_R%!u7$0!#^/&0O2!#aW$QAdOBQ2l!s%$!sB$2l!#^K+QAfQAhQ!#]0%kQAmQ!#[O$ApQArQ!#YVo!#A=K!$^R4gQAvO3SBP!#V7-!#V~4!#YM-BP!1%[N!#VA?=O2!$1H/!#V>-6!#V>>!#Um%!#VC'if=QA}!#V90jf=!s1&A~f=!#V4i!#TQ<B4Q!#S|v!#P%B?YQ>JQ!#S0EB:!soG!#R^~!#R^8B!174B!#R[$=n!#R[`!0-e$!#R[CCO6!#RXj|!z9$P!#|tN!x%;H!uRG!#R9|AP!$#6vAO!srgAO!$#32B5O2Q?6!tyi!0/:%6!sr4!uV@k!|_$\Q?Y!0R0%!$#&&!$$d,!#So~!#So+pB013!sb$36i3>5__x1!#wK$>!sG$!#Sl/!s>$7i3?4__p!s[%?!#9^Y!#Sx';!0L9$!#Q7$f;!#Sx&=!s9+8!#SB/?!s>&4!1&3$=O2!sX'@!s@,!#Su0B!s?&>f4!#Su,!sM$2fC!#SJ,=Q1E!3oX$!#Su$?;Q1cf6!%5,$!sJ-Q>xf6!#Sb,<!#Sb$!se$>f!0oD+~f=!#@r'!s%$!1'n$f;O2!sZ%Tf9!t'%!#Sm~!#SmH3>!#E`$!s+$!#Ss/!s+$?f0QB=QB>Q1cQB!<6S$QBAQ!#RoL!#RZ&!#Rx$BD!$&a%!#RgLK!{S$!#Qq$!#R[S!s+$!#RH%!s+$!sJ$3<p!#R3BBEQBF!$&i$?O<!$[_&!2J-6Q@z!#V#$!1:m$cf0Q1s!$Ml~!$MlD1!$:NK!$yu%!$:9:!sU&h!$:f-!$:FR!$xQa!$xC-B;!$x,N!$w<D!#e>~!#e>2!$L,$B;!#845!$vF~!$vFQ!$v='3!1oY$!$v=,@kQASQATQ!$7j$AEQ?a!$7]~!$7]eQ1r!$Ys%pQAG!$u_&M!#SD>!$7`~1cQBQ!~{$eQ!<PE4Q@zO4g04@9Q!$eH$IO2O6g00^<!$'<%!%CI4!sZ$!%Ca6!<Q9%BR!#:K$!2Wo8!sK%O1SBSQBQO2SBTg04AO!t=<p!%4O$QBRO3SB!xu$BSQ1pQ@]!#wQ$Vp+04=O3g04AjQBUQ!s8+QBV!$d\/!$8z&SBW!#<R&!$2y$BWO3SBXeQBX!$dY/cO2SBY!$wq-BY!$wq&!$b['!$/E,!s9,!uC$A>QA=!$/80cQA=!sF-!sV%!$wqDi!$/5&dO!$wqb!#boC!#b%D>R!#4OB!#a5~!#a5ZA?!#a5~!#a5/1c!22]$QBJQBKQBLQ!#`^&AE!#`Wu>!#`WB>!}C:+055O4O1QBSf?p+04T!#`n~!#`n8i3@1HpB213@QBT!,$2$4<OYi3A4Eacc!sA$Ai3B4Elen!s4$Bi3C5Hinv!wu$3Ci3D3MI!#Jh$Di3E3WM!s3%!$?Y%n20!2Vv$1012!s/$00!sF$@i3F3MU!sS%F!sSEG3GH!sS%G!sS'1!sS<H4STK!sT%H!t%+1!sT;I3FR!sS%I!sSCp+01Uf0O6!s5%!tX+!t&<J2m!t%%J!t%7!<@e$!sR'K2w!s~%K!sREL2w!#NW$L!sREM2w!#cH$M!sREN2w!t~%N!sREO3y!}`%3O!sSEP3y!~;%3P!sSEQ3y!0?h$3Q!sSER3y!0@-$3R!sSES3y2!#gr$S!sSET3y!0@j$3T!sSEU3y18!s3$U!sSEV2b7!s2$V!sREW2b!y,%W!sREX2b!wX%X!sREY2b!wW%Y!sREZ2b!wV%Z!sRE[2b!wU%[!sRE\2b!wT%\!sRE]2b!s2%]!sRE^2w!tR%^!sRE_2w!tR%_!sRE`2w!s2%`!sREa2r!s2%a!sRC!s+$0O:i3b2!2JQ$3b!%VtP2gQ=!/6c-2!7ch,=!/6d'!2dq'O!%Vp12!7ch?!2Do&!&P3$!%Vn%!2DkC!'$:$!2x{;!7ch22!7ch+=CO2SBZQ=HQ=J!2\<Hg!u?'!7cp$B!%W_%p!2E_5OOp!,#C$6p!'Q&$;p!&&P$!%Wn+ei3c2_H!w]$ci3d3Ok!{d%d!x870!s#$!xd'e3Ok!z9%e!sSEf3Ok!z:%f!sS?2!y:'ci3g4Hgok!s4$g!sZ+!#;O3i3h1a!s_$hi3i3H!sX&i!sl%!tgA2T!s+$Uf~f0f2f1O8i3j4Enx2!sw$j!sJ0!sp&!#;G<k3Elo!s3$k!v-El3Hhv!s3$l!sSEm3Hx!s3%m!sSEn4Hpo!w1%n!sTEo4Hpo!s4%o!sTEp4E!;T~%3p!sTEq4Eou!sT%q!sTC!w'$H!#3EF2I!sLHJ!sLHK!sLHL!sLHM!sLHN!sLHO!sLHP!sLHQ!sLHR!sLH!#=[=i3r1e!|F$ri3s2MI!s]$si3t3STK!s3$t!sd+!#FN5!}x%u3Hcl!sS$ui3v4Hr!~-&v!sa?!z,%w2H!$a#$w!sREx3Her!s3$x!sSEy3Hgf!s3$y!sSEz2FR!s2$z!vI7!sR1{3Hf!tT%{!sSE|4Hen!#39$|!sT'!#4;62!sT$}3Hz!s3%}i3~3Hfc!s`$~i405Hfro!vH$40i414Hpos!s4$1i422Hu!s2$2i433Hr!wQ$43i442Hb!s2$4i452H!u+$45i463Hw!sK%6i473Hn'!s3$7i484Hn!<wz$48i494Hn!#4r$49i4:3Enx!s3$:i4;2Hh!s2$;i4<3Es!sL%<i4=4Hi!uh%4=i4>3Hl!wL$4>i4?3E!s3&?i4@2!uT%4@i4A1F!s1$ApB012!s~$2i!s+$!#7t$!yd$2!uf$2!;bw$!uf$2!t5$2!;d$$!th$2y!s+$z!s+${!s+$|!s+$}!s+$!{u%Si4B4lef!sp$4Bi4C4re!;e4$4Ci4D3ac!th%Di4E2m2!s2$Ei4F2!sK&!<ep$Wo").
Qed.

(** memcpy returned (0x18fac) with no newline found and room left: the state updated, the copy loop again. *)
Lemma pg_cpy_more : forall (P : machine_state -> Prop) (g : G) (st : St) (m2 : mem) (acc : list Z) (left nxt : Z)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  left = len0 - 1 - zlen acc -> pg_inv st m2 g -> x_have (g_x g) <> 0 ->
  (forall p, b_ptr (g_out g) = Some p -> nxt = addr p + x_next (g_x g)) ->
  0 < nxt -> nxt + Z.min (x_have (g_x g)) left < 2 ^ 63 -> 0 < pg_n' g left < left ->
  pg_n' g left <= x_have (g_x g) -> x_pos (g_x g) + left <= gz_used g0 + len0 - 1 ->
  (forall (m3 : mem) (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x25 t3 t4 t5 t6 : word),
     pg_inv st m3 (pg_upd g (pg_n' g left)) -> munch [(A, A + 136)] m2 m3 -> wmono usegs m2 m3 ->
     P (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
               (wz (Bf + zlen acc + pg_n' g left)) x19 x20 x21 (wz (left - pg_n' g left)) (wz (-1))
               (wz (x_have (g_x g) - pg_n' g left)) x25 s11 t3 t4 t5 t6)
          F (wz UPC_GGT_LOOP) fc None m3 (seg_rom usegs))) ->
  evt usegs P
    (MS (mkR (wz UPC_GGT_CPY) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             (wz (Bf + zlen acc)) (wz 0) (wz (pg_n' g left)) (wz nxt) (wz left) (wz (-1))
             (wz (Z.min (x_have (g_x g)) left)) (wz (pg_n' g left)) s11 t3 t4 t5 t6)
        F (wz UPC_GGT_CPY) fc None m2 (seg_rom usegs)).
Proof using HU Hlen0 HBf63 HBf HA0 HAlo Hsp63 Hlo0 HspE HlenE zri_frame zrd_frame LAWS Hs96 stack_of.
  intros P g st m2 acc left nxt t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Elf Hinv Hh Enx Hnx0 Hnx1 Hn'1 Hn'2
         Hpos K.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m2 g Hinv) as [STK MI].
  destruct (pg_head st m2 g Hinv Hh) as (nxt2 & inp & outp & start & skip & how & eof & past & rst & pad0 & pad1 & po &
                                         Eout & Enxt & Hpo0 & Hpo1 & Hx0 & Hhv & Elo & Hhead & Hupd).
  assert (Enx2 : nxt2 = nxt) by (rewrite (Enx po Eout); exact Enxt). clear Enxt.
  subst nxt2.
  destruct Hgf as [_ Hok]. destruct (Hok g eq_refl) as [Hgok _]. pose proof Hgok as (Ok1 & Ok2 & Ok3 & _).
  unfold POS_MAX in *.
  eapply evt_cut.
  { eapply ugl_more with (A := A) (lo := lo) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g)))
      (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (how := how)
      (start := start) (eof := eof) (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip)
      (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1);
      first [exact FR | exact STK | exact Hhead | exact MI | lia]. }
  intros ms3 (r0 & w0 & w1 & w2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y19 & y20 & y21 & y25 & w3 & w4 & w5 & w6 &
              m3 & -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
  apply evt_done. apply K; [exact (Hupd m3 (pg_n' g left) MU3 WM3 MI3 FR3 GH3 ltac:(lia) ltac:(lia))| exact MU3|
                            exact WM3].
Qed.

(** The copy loop (0x1fd2c): [acc] read into the caller's buffer, [left] bytes of room. *)
Lemma pg_main : forall n (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte) (bp left : Z)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x25 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  bp = Bf + zlen acc -> left = len0 - 1 - zlen acc -> 0 < left -> pg_inv st m g -> g_seek g = 0 ->
  u8arr usegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr usegs m bp rest ->
  x_pos (g_x g) + left <= gz_used g0 + len0 - 1 -> pg_from g -> frm0 fc ->
  implM usegs (gzgets_loop gops gfuel n g left acc) st (fun r s' ms' => implM usegs (pg_kl r) s' Q ms')
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             (wz bp) x19 x20 x21 (wz left) (wz (-1)) (wz (x_have (g_x g))) x25 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_LOOP) fc None m (seg_rom usegs)).
Proof using Hm0 HU HBfs Hlen0 HBf63 HBf HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE FETCHC zri_frame zrd_frame CLAWS LAWS Hsf Hs96 stack_of gunr_munr gbind_mbind gret_mret.
  induction n as [|n IH]; intros g st m acc rest bp left ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x25 t3 t4 t5 t6
    F fc Ebp Elf Hlf Hinv Es0 Hb Hrl Hu Hpos Hfrom Hfc.
  { cbn [gzgets_loop]. apply pg_implM_gunr. }
  assert (BODY : forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte) (left : Z)
      (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x25 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    left = len0 - 1 - zlen acc -> 0 < left -> pg_inv st m g -> g_seek g = 0 -> x_have (g_x g) <> 0 ->
    u8arr usegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr usegs m (Bf + zlen acc) rest ->
    x_pos (g_x g) + left <= gz_used g0 + len0 - 1 -> pg_from g -> frm0 fc ->
    implM usegs (pg_body n g left acc) st (fun r s' ms' => implM usegs (pg_kl r) s' Q ms')
      (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
               (wz (Bf + zlen acc)) x19 x20 x21 (wz left) (wz (-1)) (wz (x_have (g_x g))) x25 s11 t3 t4 t5 t6)
          F (wz UPC_GGT_BODY) fc None m (seg_rom usegs))).
  { clear g st m acc rest bp left ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x25 t3 t4 t5 t6 F fc Ebp Elf Hlf Hinv Es0 Hb
      Hrl Hu Hpos Hfrom Hfc.
    intros g st m acc rest left ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x25 t3 t4 t5 t6 F fc
      Elf Hlf Hinv Es0 Eh0 Hb Hrl Hu Hpos Hfrom Hfc.
    assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
    pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
    destruct (Her g eq_refl Hm) as (_ & _ & Eain & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hbytes & _).
    assert (Hwr : Forall (fun v => 0 <= v < 256) (pg_w g left)) by (apply pg_forall_lsub; exact Hbytes).
    destruct (pg_find_cases g left Hwr) as [(i & Eb & Hi & Ef & En')|(Eb & Ef & En')].
    + (* the newline found: the bytes through it, the exit *)
      rewrite (pg_body_found n g left acc i _ Ef).
      change (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left)) with (pg_w g left).
      rewrite <- En'.
      apply pg_implM_gret. cbv beta.
      eapply pg_chr_cpy; [exact Elf| exact Hlf| exact Hinv| exact Eh0| exact Hb| exact Hrl| exact Hu| exact Hbytes|].
      intros m2 nxt v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 Hinv2 Enx Hnx0 Hnx1 Hn' Hwl Hb2 Hu2. cbv beta.
      eapply pg_cpy_exit; [exact Elf| exact Hlf| exact Hinv2| exact Es0| exact Eh0| exact Enx| exact Hnx0| exact Hnx1|
                           exact Hn'| exact Hwl| | exact Hb2| exact Hrl| exact Hu2| exact Hpos| exact Hfrom| exact Hfc].
      left. unfold pg_r. rewrite Eb. cbv beta iota. lia.
    + (* no newline *)
      rewrite (pg_body_nf n g left acc Ef).
      change (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left)) with (pg_w g left).
      rewrite <- En'.
      assert (Er0 : forall nxt, pg_r g left nxt = 0) by (intros nxt; unfold pg_r; rewrite Eb; reflexivity).
      destruct (Z.eq_dec (left - pg_n' g left) 0) as [El0|El0].
      * (* left bytes copied: the exit *)
        rewrite El0. replace (negb (0 =? 0)) with false by reflexivity. cbv iota.
        apply pg_implM_gret. cbv beta.
        eapply pg_chr_cpy; [exact Elf| exact Hlf| exact Hinv| exact Eh0| exact Hb| exact Hrl| exact Hu| exact Hbytes|].
        intros m2 nxt v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 Hinv2 Enx Hnx0 Hnx1 Hn' Hwl Hb2 Hu2. cbv beta.
        eapply pg_cpy_exit; [exact Elf| exact Hlf| exact Hinv2| exact Es0| exact Eh0| exact Enx| exact Hnx0| exact Hnx1|
                             exact Hn'| exact Hwl| | exact Hb2| exact Hrl| exact Hu2| exact Hpos| exact Hfrom| exact Hfc].
        right. split; [apply Er0| lia].
      * (* room left: the copy loop again *)
        replace (negb (left - pg_n' g left =? 0)) with true
          by (rewrite (proj2 (Z.eqb_neq _ _) El0); reflexivity).
        cbv iota.
        apply pg_implM_of_evt.
        eapply pg_chr_cpy; [exact Elf| exact Hlf| exact Hinv| exact Eh0| exact Hb| exact Hrl| exact Hu| exact Hbytes|].
        intros m2 nxt v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 Hinv2 Enx Hnx0 Hnx1 Hn' Hwl Hb2 Hu2. cbv beta.
        rewrite (Er0 nxt).
        apply pg_implM_of_evt.
        assert (Elen : zlen (firstn (Z.to_nat (pg_n' g left)) (pg_w g left)) = pg_n' g left)
          by (apply pg_zlen_firstn; lia).
        eapply pg_cpy_more; [exact Elf| exact Hinv2| exact Eh0| exact Enx| exact Hnx0| exact Hnx1| lia| lia| exact Hpos|].
        intros m3 r0 w0 w1 w2 b0 b1 b2 b3 b4 b5 b6 b7 y19 y20 y21 y25 w3 w4 w5 w6 Hinv3 MU3 WM3. cbv beta.
        eapply (IH (pg_upd g (pg_n' g left)) st m3 (acc ++ firstn (Z.to_nat (pg_n' g left)) (pg_w g left))
                   (skipn (Z.to_nat (pg_n' g left)) rest));
          [| | lia| exact Hinv3| exact Es0| | | | | | exact Hfc].
        -- rewrite pg_zlen_app, Elen. lia.
        -- rewrite pg_zlen_app, Elen. lia.
        -- eapply (pg_arr_head st m2 m3 g); [exact Hinv2| exact MU3| exact WM3| lia|
                                            rewrite pg_len_gz_bytes, pg_zlen_app, Elen; lia| exact Hb2].
        -- rewrite length_skipn, pg_zlen_app, Elen. lia.
        -- eapply (pg_arr_head st m2 m3 g); [exact Hinv2| exact MU3| exact WM3| lia| rewrite length_skipn; lia|
                                            exact Hu2].
        -- cbn [pg_upd set_pos set_x g_x x_pos]. lia.
        -- split; [exact (proj1 Hfrom)| cbn [pg_upd set_pos set_x g_x x_pos]; pose proof (proj2 Hfrom); lia]. }
  subst bp.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Eh0|Eh0].
  2: { (* bytes in out *)
    apply pg_loop_have; [exact Eh0|].
    pose proof (pg_have_rng st m g Hinv Eh0) as Hhr.
    eapply implM_evt; [eapply ugl_top_have with (A := A); exact Hhr|].
    intros ms1 E1. subst ms1.
    eapply BODY; [exact Elf| exact Hlf| exact Hinv| exact Es0| exact Eh0| exact Hb| exact Hrl| exact Hu| exact Hpos|
                  exact Hfrom| exact Hfc]. }
  (* out empty: gz_fetch *)
  apply pg_loop_fetch; [exact Eh0|].
  rewrite Eh0.
  eapply implM_evt; [eapply ugl_to_fetch with (A := A)|].
  intros ms1 (u0 & u1 & u2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & ->).
  pose proof (FETCHC g A Eh0) as FC. unfold gz_contract, call_contract in FC.
  eapply implM_mono.
  { change (wz GZ_FETCH) with (wz (gzio_pc_u FGz_fetch)).
    eapply FC; [exact Henv| cbv beta; unfold rd_live; exact (conj (conj Hgf eq_refl) (conj Hm (conj Her Hrok)))|
                rewrite pg_sp'; lia| exact pg_sp_mod| exact Hfc]. }
  intros [g1 r1] st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
  destruct Hres as [(Ec0 & Hr & Hm1 & Hgf2 & Her1 & Hrok1) [Hpos1 Hlr1]].
  cbn [fst snd] in Ec0, Hr, Hm1, Hgf2, Her1, Hrok1, Hpos1, Hlr1.
  rewrite ret_pc_even by (unfold UPC_GGT_MFETCH; lia).
  destruct (pg_fetch_ret st st2 m m2 g g1 Hinv Hfr2 Henv2 Hgf2 Her1 Hm1 Hrok1) as [Hinv2 Hkeep].
  destruct (pg_stk st2 m2 g1 Hinv2) as [STK2 MI2]. pose proof Hinv2 as (_ & _ & FR2 & _).
  destruct (pg_arr_keep m m2 acc rest Hkeep ltac:(lia) Hrl Hb Hu) as [Hb2 Hu2].
  destruct (Her1 g1 eq_refl Hm1) as (_ & _ & Eain1 & _).
  assert (Hfrom1 : pg_from g1)
    by (split; [rewrite (same_pos_fd g g1 Hpos1); exact (proj1 Hfrom)| rewrite (proj1 Hpos1); exact (proj2 Hfrom)]).
  assert (Eused1 : gz_used g1 = x_pos (g_x g)) by (rewrite (same_pos_used g g1 Hpos1); exact (pg_used0 g Es0)).
  assert (Es1 : g_seek g1 = 0) by (rewrite (proj1 (proj2 Hpos1)); exact Es0).
  assert (Hpos1' : x_pos (g_x g1) + left <= gz_used g0 + len0 - 1) by (rewrite (proj1 Hpos1); exact Hpos).
  subst e0. rewrite (pa_gzw_wz r1). cbv beta. cbn [fst snd].
  destruct (Z.eq_dec (x_have (g_x g1)) 0) as [Eh1|Eh1].
  2: { (* bytes in out after gz_fetch: the body *)
    replace ((r1 =? -1) && (x_have (g_x g1) =? 0)) with false
      by (rewrite (proj2 (Z.eqb_neq _ _) Eh1), andb_false_r; reflexivity).
    replace (x_have (g_x g1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Eh1).
    cbv iota.
    pose proof (pg_have_rng st2 m2 g1 Hinv2 Eh1) as Hhr.
    destruct (pg_head st2 m2 g1 Hinv2 Eh1) as (nx1 & ip1 & op1 & sa1 & sk1 & hw1 & eo1 & pa1 & rs1 & q0 & q1 & po1 &
                                              _ & _ & _ & _ & _ & _ & _ & Hh1 & _).
    eapply implM_evt.
    { eapply ugl_fetch_have with (A := A) (mode := g_mode g1) (fd := g_fd g1)
          (path := addr (fst (g_path g1))) (size := g_size g1) (want := g_want g1) (inp := ip1) (outp := op1)
          (direct := g_direct g1) (how := hw1) (start := sa1) (eof := eo1) (level := g_level g1)
          (strategy := g_strategy g1) (reset := rs1) (skip := sk1) (err := g_err g1) (msg := msg_addr addr g1)
          (pad0 := pad0_14 g1 q0) (pad1 := q1);
        first [exact Hh1 | exact Hr | lia]. }
    intros ms3 (r0 & w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y20 & y21 & y22 & y26 & w3 & w4 & w5 & w6 & ->).
    eapply BODY; [exact Elf| exact Hlf| exact Hinv2| exact Es1| exact Eh1| exact Hb2| exact Hrl| exact Hu2| exact Hpos1'|
                  exact Hfrom1| exact Hfc2]. }
  rewrite Eh1. replace (0 =? 0) with true by reflexivity. rewrite andb_true_r.
  pose proof Hgf2 as Hgf2'. destruct Hgf2' as [[Hfile1 Hrel1] Hok1].
  destruct (Hok1 g1 eq_refl) as [Hgok1 [HA1 HA1']].
  destruct Hrel1 as (nx1 & ip1 & op1 & sa1 & sk1 & ni1 & no1 & ti1 & to1 & hw1 & eo1 & pa1 & rs1 & ao1 & q0 & q1 &
                     z1 & z2 & Hh1 & Hzs1 & Hf1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
  assert (Hhv1 : x_have (g_x g1) = 0) by exact Eh1.
  destruct Hr as [Er|Er]; subst r1.
  - (* 0: the end of the file, past = 1 *)
    replace (0 =? -1) with false by reflexivity. cbv iota. cbv beta.
    assert (Hgf3 : forall m3, munch [(A, A + 136)] m2 m3 -> wmono usegs m2 m3 ->
              rw_cells usegs m3 A (gz_head (x_have (g_x g1)) nx1 (x_pos (g_x g1)) (g_mode g1) (g_fd g1)
                                     (addr (fst (g_path g1))) (g_size g1) (g_want g1) ip1 op1 (g_direct g1) hw1 sa1
                                     eo1 1 (g_level g1) (g_strategy g1) rs1 sk1 (g_seek g1) (g_err g1)
                                     (msg_addr addr g1) (pad0_14 g1 q0) q1) ->
              gzh st2 m3 A (Some (set_past 1 g1))).
    { intros m3 MU3 WM3 GH3.
      eapply (pg_rel_hd st2 m2 m3 g1 (set_past 1 g1) A nx1 nx1 ip1 op1 sa1 sk1 ni1 no1 ti1 to1 hw1 eo1 pa1 1 rs1 ao1
                q0 q1 z1 z2);
        [exact Hfile1| exact (pg_past_ok g1 Hgok1)| exact HA1| exact HA1'| exact Eain1| exact Hzs1| exact Hf1|
         exact Hmem1| exact Hz1| exact Hdisj1| exact Hrng1| exact MU3| exact WM3| exact GH3|
         exact (pg_past_fields g1 _ _ _ _ _ _ _ _ _ _ _ _ Hf1 Hm1)| exact Eain1| reflexivity| reflexivity|
         reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity]. }
    eapply evt_cut.
    { eapply ugl_past with (A := A) (lo := lo) (mode := g_mode g1) (fd := g_fd g1)
            (path := addr (fst (g_path g1))) (size := g_size g1) (want := g_want g1) (inp := ip1) (outp := op1)
            (direct := g_direct g1) (how := hw1) (start := sa1) (eof := eo1) (level := g_level g1)
            (strategy := g_strategy g1) (reset := rs1) (skip := sk1) (err := g_err g1) (msg := msg_addr addr g1)
            (pad0 := pad0_14 g1 q0) (pad1 := q1);
        first [exact FR2 | exact STK2 | exact Hh1 | exact MI2 | exact Hhv1 | lia]. }
    intros ms3 (r0 & w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y19 & y20 & y22 & y23 & y24 & y25 & y26 &
                w3 & w4 & w5 & w6 & m3 & -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
    pose proof (pg_inv_head st2 m2 m3 g1 (set_past 1 g1) Hinv2 MU3 WM3 MI3 FR3 (Hgf3 m3 MU3 WM3 GH3)
                  (pg_past_er g1 Her1) Hm1 (pg_rd_same g1 (set_past 1 g1) st2 Hrok1 eq_refl eq_refl) eq_refl)
      as Hinv3.
    apply evt_done.
    eapply (pg_exit_bytes (set_past 1 g1) st2 m3 acc rest);
      [reflexivity| exact Hinv3| lia| | exact Hrl| | | exact Hfrom1| exact Hfc2].
    + eapply (pg_arr_head st2 m2 m3 g1); [exact Hinv2| exact MU3| exact WM3| lia| rewrite pg_len_gz_bytes; lia|
                                         exact Hb2].
    + eapply (pg_arr_head st2 m2 m3 g1); [exact Hinv2| exact MU3| exact WM3| lia| lia| exact Hu2].
    + change (gz_used (set_past 1 g1)) with (gz_used g1). rewrite Eused1. lia.
  - (* -1 with out empty: the exit with what was read *)
    replace (-1 =? -1) with true by reflexivity. cbv iota. cbv beta.
    eapply evt_cut.
    { eapply ugl_fetch_end with (A := A) (lo := lo) (mode := g_mode g1) (fd := g_fd g1)
            (path := addr (fst (g_path g1))) (size := g_size g1) (want := g_want g1) (inp := ip1) (outp := op1)
            (direct := g_direct g1) (how := hw1) (start := sa1) (eof := eo1) (level := g_level g1)
            (strategy := g_strategy g1) (reset := rs1) (skip := sk1) (err := g_err g1) (msg := msg_addr addr g1)
            (pad0 := pad0_14 g1 q0) (pad1 := q1);
        first [exact FR2 | exact STK2 | exact Hh1 | exact MI2 | exact Hhv1 | lia]. }
    intros ms3 (r0 & w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y19 & y20 & y22 & y23 & y24 & y25 & y26 &
                w3 & w4 & w5 & w6 & m3 & -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
    pose proof (pg_inv_same st2 m2 m3 g1 Hinv2 MU3 WM3 MI3 FR3) as Hinv3.
    apply evt_done.
    eapply (pg_exit_bytes g1 st2 m3 acc rest);
      [reflexivity| exact Hinv3| lia| | exact Hrl| | rewrite Eused1; lia| exact Hfrom1| exact Hfc2].
    + eapply u8arr_transport; [exact Hb2| exact MU3| exact WM3| exact I].
    + eapply u8arr_transport; [exact Hu2| exact MU3| exact WM3| exact I].
Qed.

(** The main part (0x18f3c) with left = len - 1 >= 1: the copy loop. *)
Lemma pg_after_skip : forall (g : G) (st : St) (m : mem)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x23 x24 x25 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  pg_inv st m g -> g_seek g = 0 -> x_pos (g_x g) <= gz_used g0 -> rd_arr usegs m Bf len0 -> pg_from g -> frm0 fc ->
  1 < len0 ->
  implM usegs (gbind gops (gzgets_loop gops gfuel gfuel g (len0 - 1) []) pg_kl) st Q
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             x18 x19 x20 x21 (wz (len0 - 1)) x23 x24 x25 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_MAIN) fc None m (seg_rom usegs)).
Proof using Hm0 HU HBfs Hlen0 HBf63 HBf HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE FETCHC zri_frame zrd_frame CLAWS LAWS Hsf Hs96 stack_of gunr_munr gbind_mbind gret_mret.
  intros g st m ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x23 x24 x25 t3 t4 t5 t6 F fc Hinv Es0 Hp0
         [bs [Hbl Hbs]] Hfrom Hfc Hl1.
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  apply pg_implM_gbind'.
  pose proof Hgf as Hgf0. destruct Hgf0 as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & _).
  pose proof Hgok as (Ok1 & _).
  eapply implM_evt.
  { eapply ugm_start with (A := A) (lo := lo) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g)))
      (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (how := how)
      (start := start) (eof := eof) (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip)
      (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1);
      first [exact FR | exact STK | exact Hhead | exact MI | lia]. }
  intros ms1 (r0 & w0 & w1 & w2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y19 & y20 & y21 & y25 & w3 & w4 & w5 & w6 &
              m1 & -> & FR1 & STK1 & _ & MU1 & WM1 & MI1).
  pose proof (pg_inv_same st m m1 g Hinv MU1 WM1 MI1 FR1) as Hinv1.
  eapply (pg_main gfuel g st m1 [] bs Bf (len0 - 1)); [| | lia| exact Hinv1| exact Es0| | | | | exact Hfrom| exact Hfc].
  + unfold zlen; cbn; lia.
  + unfold zlen; cbn; lia.
  + change (gz_bytes []) with (@nil byte). apply pg_u8arr_nil. lia.
  + unfold zlen; cbn; lia.
  + eapply u8arr_transport; [exact Hbs| exact MU1| exact WM1| exact I].
  + lia.
Qed.

(** At the entry, the frame pushed: the invariant. *)
Lemma pg_entry_inv : forall m1, munch [(lo, bv_unsigned sp)] mE m1 -> wmono usegs mE m1 -> mem_inv usegs m1 ->
  ugt_frame m1 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> gzh sE mE A (Some g0) -> src_ok g0 -> gz_er (Some g0) ->
  rd_ok rd_eof (Some g0) sE -> client c sE sp Bf len0 -> pg_inv sE m1 g0.
Proof using Hm0 Hsp63 Hlo0 HlenE HenvE zri_frame zrd_frame law_below LAWS Hs96 stack_of.
  intros m1 MU WM MI1 FR1 Hgf Hsrc Her Hrok Hcl. laws.
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hbelow.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in Hbelow.
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g0))) mE m1).
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  refine (conj _ (conj _ (conj FR1 (conj _ (conj Her (conj Hm0 (conj Hrok Hcl))))))).
  - exact (Lpush c sE mE m1 _ sp (wz (bv_unsigned sp + -96)) tp lo HenvE ltac:(rewrite pg_sp'; lia) MU' WM MI1).
  - eapply Lloc; [exact MU| exact WM| do 3 eexists; split; [exact HenvE| lia]].
  - eapply pg_gzf_away; [exact Hgf| exact Hsrc| exact MU| exact WM|].
    eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I].
Qed.

(** gzgets on a read handle from its entry: the fatal-error test, the frame, the pending seek (gz_skip by its
    contract), then the main part. *)
Lemma pg_entry : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  A mod 16 = 0 ->
  gzh sE mE A (Some g0) -> src_ok g0 -> gz_er (Some g0) -> rd_ok rd_eof (Some g0) sE -> client c sE sp Bf len0 ->
  rd_arr usegs mE Bf len0 -> frm0 fc ->
  implM usegs (gzgets gops gfuel (Some g0) len0) sE Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz Bf) (wz len0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz UGZ_GETS) fc None mE (seg_rom usegs)).
Proof using Hm0 HU HBfs Hlen0 HBf63 HBf HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE SKIPC FETCHC zri_frame zrd_frame law_below CLAWS LAWS Hss skip_stack Hsf Hs96 stack_of gunr_munr gbind_mbind gret_mret.
  intros t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc HAal Hgf Hsrc Her Hrok Hcl Harr Hfc. laws.
  pose proof (Lstk _ _ _ _ _ _ _ HenvE) as STK. pose proof (Lmi _ _ _ _ _ _ _ HenvE) as MI.
  pose proof Hgf as Hf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g0 eq_refl) as [Hgok [HA' HA63]].
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & ?Hag).
  unfold in_int in Ok4, Ok17, Ok18. unfold POS_MAX in Ok16.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & _).
  assert (Hfrom0 : pg_from g0) by (split; [reflexivity| lia]).
  destruct (Her g0 eq_refl Hm0) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hag0).
  assert (Hpad : firstn 4 (skipn 8 (pad0_14 g0 pad0)) = le4 (wz 0)).
  { rewrite (C2WErr14.pad0_14_again g0 pad0) by (eapply GzHead14.head_cells_pad0_len; exact Hhead).
    rewrite Hag0. reflexivity. }
  rewrite pg_unfold.
  replace (len0 <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
  destruct (not_reading g0) eqn:Enr.
  - (* a fatal error: NULL *)
    apply pg_implM_gret.
    destruct (pg_not_reading g0 Enr) as [Hc|(E1 & E2 & E3 & E4)]; [contradiction|].
    eapply evt_mono.
    { eapply ugt_bad with (A := A) (lo := lo) (mode := g_mode g0) (fd := g_fd g0) (path := addr (fst (g_path g0)))
        (size := g_size g0) (want := g_want g0) (inp := inp) (outp := outp) (direct := g_direct g0) (how := how)
        (start := start) (eof := eof) (level := g_level g0) (strategy := g_strategy g0) (reset := rst) (skip := skip)
        (err := g_err g0) (msg := msg_addr addr g0) (pad0 := pad0_14 g0 pad0) (pad1 := pad1);
        first [exact HAal | exact STK | exact Hhead | exact MI | exact Hm0 | exact Hpad | exact E4 | (unfold Z_OK; lia)
              | (unfold Z_BUF_ERROR; lia) | lia]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & _).
    eapply (pg_ret_entry (Some g0) A Bf len0);
      [exact HenvE| exact Hf0| exact (pf_api_read g0 Her Hm0)| exact Hrok| intros g E; injection E as <-; exact Hsrc|
       lia| exact Harr| exact HBfs| exact MU| exact WM| exact MI'| exact Hfc].
  - destruct (pg_reading g0 Enr) as [_ Herr0].
    assert (HC : g_err g0 = Z_OK \/ g_err g0 = Z_BUF_ERROR \/ x_have (g_x g0) <> 0).
    { unfold Z_OK, Z_BUF_ERROR. destruct Herr0 as [E|[E|[E|E]]]; [left| right; left| contradiction| right; right];
        exact E. }
    unfold read_unstall. rewrite Hag0. replace (negb (0 =? 0)) with false by reflexivity. cbv iota.
    apply pg_implM_gbind'. apply pg_implM_gret. apply evt_done. cbv beta.
    apply pg_implM_gbind'.
    eapply implM_evt.
    { eapply ugt_good with (A := A) (lo := lo) (mode := g_mode g0) (fd := g_fd g0) (path := addr (fst (g_path g0)))
        (size := g_size g0) (want := g_want g0) (inp := inp) (outp := outp) (direct := g_direct g0) (how := how)
        (start := start) (eof := eof) (level := g_level g0) (strategy := g_strategy g0) (reset := rst) (skip := skip)
        (err := g_err g0) (msg := msg_addr addr g0) (pad0 := pad0_14 g0 pad0) (pad1 := pad1);
        first [exact HAal | exact STK | exact Hhead | exact MI | exact Hm0 | exact Hpad | exact HC | lia]. }
    intros ms1 (r0 & w0 & w1 & w2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & w3 & w4 & w5 & w6 & m1 & -> & FR1 & STK1 & _ &
                MU1 & WM1 & MI1).
    pose proof (pg_entry_inv m1 MU1 WM1 MI1 FR1 Hf0 Hsrc Her Hrok Hcl) as Hinv1.
    assert (Harr1 : rd_arr usegs m1 Bf len0).
    { destruct Harr as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
      eapply u8arr_transport; [exact Hbs| exact MU1| exact WM1|]. cbn [disjoint_from].
      split; [rewrite Hbl; lia| exact I]. }
    (* the handle's parts at m1 *)
    pose proof Hinv1 as (_ & _ & _ & Hgf1 & _).
    pose proof Hgf1 as Hgf1'. destruct Hgf1' as [[Hfile1 Hrel1] _].
    destruct Hrel1 as (nx1 & ip1 & op1 & sa1 & sk1 & ni1 & no1 & ti1 & to1 & hw1 & eo1 & pa1 & rs1 & ao1 & q0 & q1 &
                       z1 & z2 & Hh1 & Hzs1 & Hf1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
    pose proof Hf1 as (_ & _ & _ & _ & _ & F6 & _). subst sk1.
    destruct (Her g0 eq_refl Hm0) as (_ & _ & Eain & _).
    unfold gz_skip_pending.
    destruct (Z.eq_dec (g_skip g0) 0) as [Es0|Es].
    + (* no skip pending *)
      assert (Eq0 : g_seek g0 = 0) by (rewrite Ok17, Es0; reflexivity).
      rewrite Es0. replace (negb (0 =? 0)) with false by reflexivity. cbv iota. apply pg_implM_gret.
      unfold pg_ks. replace (0 =? -1) with false by reflexivity. cbv iota.
      destruct (Z.eq_dec len0 1) as [E1|E1].
      * (* len = 1: the empty string *)
        replace (len0 - 1 =? 0) with true by (rewrite E1; reflexivity). cbv iota.
        replace (wz len0) with (wz 1) by (rewrite E1; reflexivity).
        eapply evt_cut.
        { eapply ugt_s_noseek_one with (A := A) (lo := lo) (mode := g_mode g0) (fd := g_fd g0)
            (path := addr (fst (g_path g0))) (size := g_size g0) (want := g_want g0) (inp := ip1) (outp := op1)
            (direct := g_direct g0) (how := hw1) (start := sa1) (eof := eo1) (level := g_level g0)
            (strategy := g_strategy g0) (reset := rs1) (skip := g_skip g0) (err := g_err g0) (msg := msg_addr addr g0)
            (pad0 := pad0_14 g0 q0) (pad1 := q1);
            first [exact FR1 | exact STK1 | exact Hh1 | exact MI1 | lia]. }
        intros ms' (r2 & h0 & h1 & h2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y19 & y20 & y22 & y23 & y24 & y25 & y26 &
                    h3 & h4 & h5 & h6 & m' & -> & FR' & STK' & _ & MU & WM & MI').
        pose proof (pg_inv_same sE m1 m' g0 Hinv1 MU WM MI' FR') as Hinv'.
        apply evt_done. apply pg_implM_gret.
        eapply pg_one_exit; [exact Hinv'| exact E1| | rewrite (pg_used0 g0 Eq0); lia| exact Hfrom0| exact Hfc].
        destruct Harr1 as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
        eapply u8arr_transport; [exact Hbs| exact MU| exact WM| exact I].
      * (* len >= 2: the main part *)
        replace (len0 - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
        eapply evt_cut.
        { eapply ugt_s_noseek with (A := A) (lo := lo) (mode := g_mode g0) (fd := g_fd g0)
            (path := addr (fst (g_path g0))) (size := g_size g0) (want := g_want g0) (inp := ip1) (outp := op1)
            (direct := g_direct g0) (how := hw1) (start := sa1) (eof := eo1) (level := g_level g0)
            (strategy := g_strategy g0) (reset := rs1) (skip := g_skip g0) (err := g_err g0) (msg := msg_addr addr g0)
            (pad0 := pad0_14 g0 q0) (pad1 := q1);
            first [exact FR1 | exact STK1 | exact Hh1 | exact MI1 | lia]. }
        intros ms2 (r1 & v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & y18 & y19 & y20 & y21 & y23 & y24 & y25 &
                    v3 & v4 & v5 & v6 & m2 & -> & FR2 & STK2 & _ & MU2 & WM2 & MI2).
        pose proof (pg_inv_same sE m1 m2 g0 Hinv1 MU2 WM2 MI2 FR2) as Hinv2.
        apply evt_done. cbv beta.
        eapply pg_after_skip; [exact Hinv2| exact Eq0| rewrite (pg_used0 g0 Eq0); lia| | exact Hfrom0| exact Hfc| lia].
        destruct Harr1 as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
        eapply u8arr_transport; [exact Hbs| exact MU2| exact WM2| exact I].
    + (* a skip pending: gz_skip(state) by its contract *)
      assert (Eseek : g_seek g0 <> 0) by (rewrite Ok17, (proj2 (Z.eqb_neq _ _) Es); discriminate).
      replace (negb (g_skip g0 =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Es); reflexivity). cbv iota.
      eapply implM_evt.
      { eapply ugt_s_seek with (A := A) (lo := lo) (mode := g_mode g0) (fd := g_fd g0)
          (path := addr (fst (g_path g0))) (size := g_size g0) (want := g_want g0) (inp := ip1) (outp := op1)
          (direct := g_direct g0) (how := hw1) (start := sa1) (eof := eo1) (level := g_level g0)
          (strategy := g_strategy g0) (reset := rs1) (skip := g_skip g0) (err := g_err g0) (msg := msg_addr addr g0)
          (pad0 := pad0_14 g0 q0) (pad1 := q1);
          first [exact FR1 | exact STK1 | exact Hh1 | exact MI1 | lia]. }
      intros ms2 (v0 & v1 & v2 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & v3 & v4 & v5 & v6 & m2 & -> & FR2 & STK2 & GH2 & MU2 &
                  WM2 & MI2).
      pose proof (pg_inv_same sE m1 m2 g0 Hinv1 MU2 WM2 MI2 FR2) as Hinv2.
      pose proof Hinv2 as (Henv2 & _ & _ & Hgf2' & _).
      assert (Harr2 : rd_arr usegs m2 Bf len0).
      { destruct Harr1 as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
        eapply u8arr_transport; [exact Hbs| exact MU2| exact WM2| exact I]. }
      assert (Hrm : x_pos (g_x g0) + g_skip g0 <= POS_MAX).
      { rewrite (pg_used_seek g0 Eseek) in HU. unfold POS_MAX in *. lia. }
      pose proof (SKIPC g0 A ltac:(lia) Hrm) as SK.
      unfold call_contract in SK.
      eapply implM_mono.
      { eapply pg_implM_mall.
        - eapply SK; [exact Henv2| | rewrite pg_sp'; lia| exact pg_sp_mod| exact Hfc].
          cbv beta. unfold rd_live.
          exact (conj (conj Hgf2' eq_refl) (conj Hm0 (conj Her Hrok))).
        - unfold gz_skip. apply (pg_skipl (x_pos (g_x g0) + g_skip g0)). reflexivity. }
      intros [g1 r1] s' ms' [Hpost Hski]. cbn [fst snd] in Hski. unfold gz_post in Hpost.
      destruct Hpost as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & FF3 & fc3 & m3 &
                         -> & Hfc3 & Henv3 & Hfr3 & Hk3 & Hres).
      destruct Hres as ((Ec0 & Hr1 & Hm1 & Hgf3 & Her3 & Hrok3) & (Hxl1 & Hxu1) & Efd1 & Eskp1 & Hsz1).
      cbn [fst snd] in Ec0, Hr1, Hm1, Hgf3, Her3, Hrok3, Hxl1, Hxu1, Efd1, Eskp1, Hsz1.
      subst c0. rewrite pa_gzw_wz.
      rewrite ret_pc_even by (unfold UPC_GGT_SKIP; lia).
      destruct (pg_fetch_ret sE s' m2 m3 g0 g1 Hinv2 Hfr3 Henv3 Hgf3 Her3 Hm1 Hrok3) as [Hinv3 Hkeep].
      destruct (pg_stk s' m3 g1 Hinv3) as [STK3 MI3]. pose proof Hinv3 as (_ & _ & FR3 & _).
      pose proof (pg_rd_arr_keep m2 m3 Hkeep Harr2) as Harr3.
      assert (Hfrom1 : pg_from g1) by (split; [exact Efd1| lia]).
      assert (Hused1 : x_pos (g_x g1) <= gz_used g0) by (rewrite (pg_used_seek g0 Eseek); lia).
      pose proof Hgf3 as [_ Hok3]. destruct (Hok3 g1 eq_refl) as [Hgok3 _].
      cbv beta. unfold pg_ks.
      destruct Hr1 as [Er|Er]; subst r1.
      * (* gz_skip returned 0 *)
        assert (Esk1 : g_seek g1 = 0) by (rewrite (gz_ok_seek g1 Hgok3), (Eskp1 eq_refl); reflexivity).
        pose proof (pg_used0 g1 Esk1) as Eu1.
        replace (0 =? -1) with false by reflexivity. cbv iota.
        destruct (Z.eq_dec len0 1) as [E1|E1].
        -- (* len = 1: the empty string *)
           replace (len0 - 1 =? 0) with true by (rewrite E1; reflexivity). cbv iota. apply pg_implM_gret.
           replace (wz len0) with (wz 1) by (rewrite E1; reflexivity).
           eapply evt_cut.
           { eapply ugt_after_skip_one with (A := A) (lo := lo) (P := fun _ : mem => True);
               first [exact FR3 | exact STK3 | exact I | exact MI3 | lia]. }
           intros ms4 (r4 & h0 & h1 & h2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y19 & y20 & y22 & y23 & y24 & y25 &
                       y26 & h3 & h4 & h5 & h6 & m4 & -> & FR4 & STK4 & _ & MU4 & WM4 & MI4).
           pose proof (pg_inv_same s' m3 m4 g1 Hinv3 MU4 WM4 MI4 FR4) as Hinv4.
           eapply pg_one_exit; [exact Hinv4| exact E1| | lia| exact Hfrom1| exact Hfc3].
           destruct Harr3 as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
           eapply u8arr_transport; [exact Hbs| exact MU4| exact WM4| exact I].
        -- (* len >= 2: the main part *)
           replace (len0 - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
           eapply implM_evt.
           { eapply ugt_after_skip_ok with (A := A) (lo := lo) (P := fun _ : mem => True);
               first [exact FR3 | exact STK3 | exact I | exact MI3 | lia]. }
           intros ms4 (r4 & o0 & o1 & o2 & f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & y18 & y19 & y20 & y21 & y23 & y24 &
                       y25 & o3 & o4 & o5 & o6 & m4 & -> & FR4 & STK4 & _ & MU4 & WM4 & MI4).
           pose proof (pg_inv_same s' m3 m4 g1 Hinv3 MU4 WM4 MI4 FR4) as Hinv4.
           eapply pg_after_skip; [exact Hinv4| exact Esk1| exact Hused1| | exact Hfrom1| exact Hfc3| lia].
           destruct Harr3 as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
           eapply u8arr_transport; [exact Hbs| exact MU4| exact WM4| exact I].
      * (* gz_skip returned -1: NULL *)
        replace (-1 =? -1) with true by reflexivity. cbv iota. apply pg_implM_gret.
        eapply evt_mono.
        { eapply ugt_after_skip_err with (A := A) (lo := lo); first [exact FR3 | exact STK3 | exact MI3 | lia]. }
        intros ms4 (h0 & h1 & h2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & h3 & h4 & h5 & h6 & m4 & -> & MU4 & WM4 & MI4 &
                    STK4 & _).
        eapply pg_exit_same; [exact Hinv3| exact MU4| exact WM4| exact MI4| | exact Hfrom1| exact Harr3| exact Hfc3].
        (* gz_skip's contract bounds x.pos of its result but not its skip after -1: gz_used g1 is not bounded here *)
        rewrite (pg_used_seek g0 Eseek). destruct (Z.eq_dec (g_seek g1) 0) as [Eq1|Eq1].
        { rewrite (pg_used0 g1 Eq1). lia. }
        rewrite (pg_used_seek g1 Eq1). destruct Hski as [Hski|Hski]; [discriminate Hski| lia].
Qed.

End Paths.

(* ------------------------------------------------------------------------- *)
(* gzgets                                                                    *)
(* ------------------------------------------------------------------------- *)

(** [GzReadContracts.gzgets_stmt] at the UBSan image. *)
Theorem gzgets_ok :
  gzgets_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client
    rd_eof.
Proof using SKIPC FETCHC zri_frame zrd_frame law_below law_img CLAWS LAWS Halign Hss skip_stack Hsf Hs96 gunr_munr gbind_mbind gret_mret Hse zrd_keeps zri_keeps ERR.
  unfold gzgets_stmt, gz_contract, call_contract. intros f file Bf len Hlen Hapi Hroom.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as ([Hf Ha0] & Ha1 & Ha2 & Hbuf & Hrok). subst a1 a2. rewrite (pa_gzw_wz len). laws.
  change (wz (gzio_pc_u FGzgets)) with (wz UGZ_GETS).
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  pose proof Hbuf as (HBf0 & HBf63 & Hcl & bs & Hbl & Hbs).
  pose proof (pg_client_stack c s m _ sp tp lo Bf (Z.max len 0) Henv Hcl) as HBfs.
  unfold in_int in Hlen.
  assert (Harr : rd_arr usegs m Bf (Z.max len 0)) by (exists bs; exact (conj Hbl Hbs)).
  destruct f as [g|].
  2: { (* NULL: NULL *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file a0.
    unfold gzgets. apply pg_implM_gret.
    eapply evt_mono; [eapply ugt_null with (lo := lo); first [exact STK | exact MI | lia]|].
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & _).
    eapply (pg_ret_entry None 0 Bf (Z.max len 0));
      [exact Henv| exact I| exact Hapi| exact Hrok| intros g E; discriminate E| lia| exact Harr| exact HBfs| exact MU|
       exact WM| exact MI'| exact Hfc]. }
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal.
  destruct (Hapi g eq_refl) as (Hsrc & _ & _).
  pose proof (api_er (Some g) Hapi) as Her.
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & _).
  unfold in_int in Ok4.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & _).
  destruct (Z.ltb_spec len 1) as [Hl1|Hl1].
  - (* len < 1: NULL *)
    rewrite pg_unfold. replace (len <? 1) with true by (symmetry; apply Z.ltb_lt; exact Hl1). cbv iota.
    apply pg_implM_gret.
    eapply evt_mono; [eapply ugt_len0 with (A := addr (g_self g)) (lo := lo); first [exact STK | exact MI | lia]|].
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & _).
    eapply (pg_ret_entry (Some g) (addr (g_self g)) Bf (Z.max len 0));
      [exact Henv| exact Hf0| exact Hapi| exact Hrok| intros g' E; injection E as <-; exact Hsrc| lia| exact Harr|
       exact HBfs| exact MU| exact WM| exact MI'| exact Hfc].
  - destruct (Z.eq_dec (g_mode g) GZ_READ) as [Hm|Hm].
    2: { (* not a read handle: NULL *)
      rewrite pg_unfold. replace (len <? 1) with false by (symmetry; apply Z.ltb_ge; exact Hl1). cbv iota.
      replace (not_reading g) with true by (unfold not_reading; rewrite (proj2 (Z.eqb_neq _ _) Hm); reflexivity).
      apply pg_implM_gret.
      eapply evt_mono.
      { eapply ugt_notread with (A := addr (g_self g)) (lo := lo) (mode := g_mode g) (fd := g_fd g)
          (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
          (direct := g_direct g) (how := how) (start := start) (eof := eof) (level := g_level g)
          (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
          (pad0 := pad0_14 g pad0) (pad1 := pad1);
          first [exact Hal | exact STK | exact Hhead | exact MI | lia]. }
      intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' &
                  _).
      eapply (pg_ret_entry (Some g) (addr (g_self g)) Bf (Z.max len 0));
        [exact Henv| exact Hf0| exact Hapi| exact Hrok| intros g' E; injection E as <-; exact Hsrc| lia| exact Harr|
         exact HBfs| exact MU| exact WM| exact MI'| exact Hfc]. }
    pose proof (Hroom g eq_refl) as HU.
    rewrite (Z.max_l len 0) in * by lia.
    eapply (pg_entry ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g (addr (g_self g)) Bf len);
      first [exact Henv | exact Hlo | exact Hsp | exact Hlo0 | exact Hsp63 | exact HAlo | exact Hnz | exact HBf0 |
             exact HBfs | exact Hm | exact Hal | exact Hf0 | exact Hsrc | exact Her | exact Hrok | exact Hcl | exact Harr |
             exact Hfc | (unfold gz_used; lia) | lia].
Qed.

End Gets.
