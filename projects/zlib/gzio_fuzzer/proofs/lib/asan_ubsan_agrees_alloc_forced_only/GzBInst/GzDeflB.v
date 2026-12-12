(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Arr FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA Zg_defl_ifaceA Z_fwA Z_deflateA Zlib_iface ZA_env Z_defl_iface L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require MallocRep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB ArtKeep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import GzDeflCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Zrd DAB_Stmt4 DAB_Q2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAA Require Import DAA_ParModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_ParStmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInst Require Import GzEnvB GzZrdB GzFqB.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzDeflB () := KReplay.lz_vm "#%SiI47Corelib4Init9Datatypes4list00!sF=prod00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6GzInst4GzSt4gptr!tK,7Numbers7BinNums1Z!ti?bool00I45stdpp9bitvector;definitions2bv00K!t/=N02!sD=8positive!sKI3!ty25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!tm>Z01!wAo2Gz6GzDefs7Z_BLOCK!u%82or!w>4!s@&eq!vm/!wX8!u$z8Z_FINISH!vi>t!tIy4zlen!tE<3pow!x1@!ySH1K!}YA1!tN=add!unr;GzContracts8disj_all!toB2K!#3J@!y,s5GzRel;ZSTREAM_PUB!u{uDeflCalls9dstate_fp!#5`z5gaddr!t+o7GzBInst6GzZrdB8dblocksA!vE~8owned_in!xZx<!xZ'SIZE!t0x5fp_of!t%o4GzBW<!vA-B5dhome!t2o3Lib5Frame=disjoint_fromC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!#<T;6option!#>Ap1B8RT_iface3rtsI!tw:?!s<25State5Model00!s\K3Run6config!u<q3GzB<!#6$,B5env_A!xIs4Step8rw_cells!t+s6ImageA5bsegs!|cx7zs_headC:!#52t7!|h%B5DeflA6d_tinA!t7~!t7&7d_toutA!#7U}4zrd!yat3Mem8bytes_at!x[x8gz_!t/$!u1tArr5u8arrC!#Ig?7Z_to_bv!#;+t!~F+3gzw!#8r~sB9in_place!#=C~6kx_off!#8H+5Lists7ListDef6Forall!#8GqA6Shadow3acc!#9Hy9rng_class!#GY<sub!y]A;bv_unsignedK!ya}9gz_callee02!t|<6modulo!|`s2FP4frm!#=oz9fdfs!s;$!u/s5RzCPS:mat_stable!u8z3ART!t%z7call_ok!t,{rt_ceil!#Tr2Peano2le00C!s@13Nat3addC!#D5;length!#DU;3nat!#DR{9rt_fram!#9Lp!t/-:FRAMES_MAX!#3:<mul!#?@~!#?@$4psiA!ve~credit!#3q<of_n!#>Yp!zU2liveK!y\@1!tLz8LIVE!xQ$!t-y4ASTA!#K[J>Riscv!sE+=machine_state!|W|8entry_stC!#`k68eq_ind_r!{M~!{M&>gd_deflate_of!#FfpGzA6ImplMA6i!s,$I!#9vrNodes4node!#P_~tsB4obsF!t0o!#Hv$Ops4gre!~Ep4Spec5Monad1M!#gb9x!#g|94Tru!vir!#BF17gz_post!t1~6in_in!#hPzlpu!}k93not!#kWA2!tbzZ_OK!t%y<Z_!#`y%END!t1y;Z_BUF_ERROR!#?<zrt_after_fC!#8eX6ms_mem!tnz6rt_sp0!t+~vsh!#5v~B9live_keep!#4yy4mre!}-96!#;s$!v[q<Z_defl!yU&ZA_DEFLATE!vcs5WalkB8asta_p!#ktp!t,,3pinC!#ezM9cfg_mode!#H5~!#H5%:!w,$entry!usy=pin_!#R`x!t2+>pin_!#RdyZ<D!#B}$State8set_str!#48o!w`3:call!t4$A!uA~7ds!t2$I!t1}=!#FX&!#ICvP9Z!#G`&5dl_io!|;~!|;&5dlayI!vOpP6Z_drep4dlay!#Gkq!#[h'3cp!#V/q6ZA_env6dpos!#llp!#8J16slow_W!t0q>Zg!t1-A8za_wpo!#Os3!#T=,f!#GXp1Z7!|6&<!|1'core!u\~eA@!s2$!sH&!t<s6M!s9$9!s,%Rep2wz!vl=s!#>mqA7ZG!|T%DREP!vdq7Z_dimgA3haI!u'zdout!t%y=zs_priv!#{xt5GzDAB7DAB_Zrd8dlayA!$+`q!#9C16cs_msg!t0~<cs_data_typ!#?'~8cs_adler!xcy3DST!u4~9ds_status!wQ~<!$@0$_STATEK!#Y;8q01C!#wY93mapC4!#fY%!sA%4List:!#l'$_ma!#M>o1Z6ZIface7z!t/%!#?q~!#?q$9dcall_wfA!u^+9micromega;ZifyClasses7rew_iff!sMB5mkrel!#d<8iff_refl!siB6mkapp2!sLB3inj!sI68Zify!u]$Inj_Z_Z!t~Eapp!#l,24Znat5Nat2Z6inj_le!sH+5!sG$8PeanoNa!#rF+!sh=7inj_!$DAq1B:Zlib!#nE%ZA_!#p~$!tT>9is_nonneg!v069SatDivModCZ_mod!sP&!sW'!#oC:>pow_pos!sNC:pow!sJ&!#uF;:comparison!$N[=7!sL%eI!u:5:ZM!xO,!s\$!w&$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!$S`<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!$L?=!v>$!t[F7!si<!$B5&2!t}I3!x9<8B!v;&C!zb@CZ!sT$Checker_sound!sXA=!sX0C!zv<4f!#_,rZ;!#<B&afe8!#9$&!t1o!#:;26!t3$A!#<Kw8zc_inputK!t+w5ZCal!$Yjq!#@c1;zstrm_of_cs!~,F3!vdx<zc_avail_!#K<q!#J0$9DAB_Stmt4<defl_pathgA4!vt~=c!vt+all!t7~:cs_next!$TDq!y;3cs!wf&!t5~!uC%out_rev!#I=~!uC+ou!$0:<3opp!zHu6DAB_Q29slow_walk!#5N~;call!$2r%!#@F?3!sD@!#;P6!#AV:!#;7D5Psatz06!sOK4!#<v=3Pol!$e1-!$et53!t6K2!$4e@2!u{N!#>yE3!#>WH!spF!#4tp!#`-27za_wpre!|5=div!{&~B3Wc!$T6w5GzFqB3fqx!$VN~!$VN%WcA_set!t8~!t8'fqx!t8$!yM'!#Ve,3!#6Tq!#u@,!$7/$_ret_!#lCq!$J/,cps_conseq!{Xq4RetF7ret_st!$74o!$=0-!$,B&!t-z:rt_pres!$o$q!#Uo/7za_same!#^773and!#^8-!sA-5proj2!z8y:asta_unpin!#_v9x!#Gcp!tI,9!tI$true!t-~_mon!$Ups3Mem7mem_inv!}btFrame5w!u-w!t&%3stk!$CysFcsr05fcsr0!#{5t6MState2MS!v0zmkR!u&z6ret_pcC!w6x3fc!z>p6Common8PropExec7seg_ro!$<Nz7aclie!$DAp!xC,7outside!#>r~!#>r$8w_!u?&!#dV;le!#k1$!#5?q!$L{0TP_A!#@F62In!s=74inc!t`p!v<39drep_bac!$`Up!#S_4tota!#S_~!#RQ%!t5%!#YVq!$M<15kee!#D/u!#7E&_ok!#Gj~!#Gj%kx!$EJs!$3b'5de_mi!~3~!~3'ENV_DENV!#t`A;!#w/%_rev!#r%Bdiv!#r%1!}M6!#zk&!#K3q!}S5out!}S%!#l5;negb!#Qn<eqb!u6+4Bool!s'$=negb_true_iff!#5h<eqb_neq!sh6>!sh$fals!siA6eqb_eq!#F58or!%>03!s@,2!$Y\75False!%B]3!$Yy-!#Hn89!s_$_ind!ue=div_mo!sG==mod_pos_boundK!#w=F2!#3+r9LiaTuning9zify_done!#[CJ5!sOK7!sOK3!#]MB2!sGC!sh7!#kT27!#[fD5!#\XH4!xJ<2ge!#>7~B>!$U<'!#?Ks!$d>':!$h_+!#6z~!#6z$C!$A4'specA_inst".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := MallocRep.wz.

Local Notation mem := (word -> option byte).

(** DInstance's call record and deflate, over a stream record's model state [dx] and a setter [sdx]. *)
Definition dcallA (c : cstrm) (inb : list Z) (ao : Z) : ZCall :=
  mkZCall (map (fun v => v mod 256) inb) ao (zstrm_of_cs c).
Definition call_strmA (c : cstrm) (inb : list Z) (ao : Z) : cstrm := cstrm_of_call (dcallA c inb ao).

(* ------------------------------------------------------------------------- *)
(* The credit, in numbers                                                    *)
(* ------------------------------------------------------------------------- *)

(** W without the input (Wc): what [phi] counts. *)
Definition WcA (x : deflate_state) : Z := ds_sym_next x / 3 + ds_lookahead x + ds_match_available x.

Lemma za_W_split : forall x, za_W x = WcA x + cs_avail_in (ds_strm x).
Proof. intros x. unfold za_W, WcA. lia. Qed.

(** The entry: a call with [n] bytes of input needs at most [phi + n + 3 * forced] (C = 1). *)
Lemma wpre_le : forall Wc n fo, 0 <= n -> 0 <= fo ->
  (3 * (Wc + n) + 49149 * fo + 16382) / 16383 <= (3 * Wc + 16382) / 16383 + n + 3 * fo.
Proof.
  intros Wc n fo Hn Hf. set (q := (3 * Wc + 16382) / 16383).
  assert (Hq : 3 * Wc + 16382 < 16383 * (q + 1)).
  { unfold q. pose proof (Z.div_mod (3 * Wc + 16382) 16383 ltac:(lia)) as E.
    pose proof (Z.mod_pos_bound (3 * Wc + 16382) 16383 ltac:(lia)) as B. lia. }
  apply Z.lt_succ_r. apply Z.div_lt_upper_bound; [lia|]. nia.
Qed.

(** The refund: compress_fuzzer's spend [za_wpost] is at most the bytes used, the drop of [phi] and [3 * forced]. *)
Lemma wpost_le : forall Wc0 Wc1 u fo, 0 <= u -> 0 <= fo ->
  (3 * (Wc0 + u - Wc1) + 49149 * fo) / 16383
  <= u + (3 * Wc0 + 16382) / 16383 - (3 * Wc1 + 16382) / 16383 + 3 * fo.
Proof.
  intros Wc0 Wc1 u fo Hu Hf.
  set (q0 := (3 * Wc0 + 16382) / 16383). set (q1 := (3 * Wc1 + 16382) / 16383).
  assert (H0 : 16383 * q0 <= 3 * Wc0 + 16382 < 16383 * (q0 + 1)).
  { unfold q0. pose proof (Z.div_mod (3 * Wc0 + 16382) 16383 ltac:(lia)) as E.
    pose proof (Z.mod_pos_bound (3 * Wc0 + 16382) 16383 ltac:(lia)) as B. lia. }
  assert (H1 : 16383 * q1 <= 3 * Wc1 + 16382 < 16383 * (q1 + 1)).
  { unfold q1. pose proof (Z.div_mod (3 * Wc1 + 16382) 16383 ltac:(lia)) as E.
    pose proof (Z.mod_pos_bound (3 * Wc1 + 16382) 16383 ltac:(lia)) as B. lia. }
  apply Z.lt_succ_r. apply Z.div_lt_upper_bound; [lia|]. nia.
Qed.

(** The forced flag is 0 or 1. *)
Lemma tail_forced_01 : forall t f, tail_forced t f = 0 \/ tail_forced t f = 1.
Proof. intros t f. unfold tail_forced. destruct (_ || _); auto. Qed.

Lemma loop_forced_01 : forall r pre f, loop_forced r pre f = 0 \/ loop_forced r pre f = 1.
Proof. intros [s [bs|]] pre f; unfold loop_forced; cbn [snd]; [left; reflexivity| apply tail_forced_01]. Qed.

Lemma strat_forced_01 : forall s f, strat_forced s f = 0 \/ strat_forced s f = 1.
Proof.
  intros s f. unfold strat_forced, slow_forced, fast_forced, huff_forced, rle_forced.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    first [left; reflexivity| apply loop_forced_01].
Qed.

Lemma defl_forced_01 : forall d f, defl_forced_core d f = 0 \/ defl_forced_core d f = 1.
Proof.
  intros d f. unfold defl_forced_core, fc_body, fc_hdr, fc_gz, fc_blocks.
  repeat match goal with
         | |- context [if ?b then _ else _] => destruct b
         | |- context [let '(_, _) := ?p in _] => destruct p as [? [?|]]
         end;
    first [left; reflexivity| apply strat_forced_01].
Qed.

(** One call's credit at the model (C = 1, phi = (3 * WcA + 16382) / 16383): the entry covers compress_fuzzer's [za_wpre], and compress_fuzzer's spend [za_wpost] fits the bytes used, the drop of phi and the drop of 3 * fqx.  The
    call state [x0] carries the input ([n] bytes); [x1] is the state deflate returns with [n - u] left; deflate
    keeps the level and the strategy ([HLSF]), so the slow walk is the same. *)
Lemma call_credit : forall inp x0 f n u,
  defl_pathgA4 inp f (deflate_core x0 f) x0 ->
  cs_avail_in (ds_strm x0) = n -> 0 <= u <= n -> cs_avail_in (ds_strm (fst (deflate_core x0 f))) = n - u ->
  slow_walk (fst (deflate_core x0 f)) = slow_walk x0 ->
  za_wpre x0 (defl_forced_core x0 f) <= (3 * WcA x0 + 16382) / 16383 + n + 3 * fqx x0 n f
  /\ za_wpost x0 (fst (deflate_core x0 f)) (defl_forced_core x0 f)
     <= u + (3 * WcA x0 + 16382) / 16383 - (3 * WcA (fst (deflate_core x0 f)) + 16382) / 16383
        + 3 * (fqx x0 n f - fqx (fst (deflate_core x0 f)) (n - u) f).
Proof.
  intros inp x0 f n u P En Hu E1 SW. set (x1 := fst (deflate_core x0 f)) in *.
  assert (Hfo : defl_forced_core x0 f <= fqx x0 n f /\
                defl_forced_core x0 f <= fqx x0 n f - fqx x1 (n - u) f).
  { destruct (defl_forced_01 x0 f) as [F0|F1].
    - rewrite F0. pose proof (fq_q3 inp x0 f n (n - u) P En ltac:(lia)) as Q3. fold x1 in Q3.
      pose proof (fqx_rng x0 n f). lia.
    - rewrite F1. pose proof (fq_q1 inp x0 f n P En F1) as Q1. rewrite Q1.
      destruct (defl_q2 inp x0 f P F1) as (S0 & L0 & A0 & M0 & FS). fold x1 in S0, L0, A0, M0, FS.
      assert (Z1 : fqx x1 (n - u) f = 0).
      { unfold fqx. destruct (Z.eqb_spec f ZIface.Z_NO_FLUSH); [reflexivity|].
        destruct (Z.eqb_spec f ZIface.Z_FINISH) as [EF|EF].
        - rewrite (FS EF), L0. reflexivity.
        - assert (N0 : n - u = 0) by (rewrite <- E1; exact A0). rewrite N0.
          unfold DAB_Q13.dquiet. rewrite S0, L0. cbn.
          assert (MA : slow_walk x1 = true -> ds_match_available x1 = 0) by (intros W1; rewrite SW in W1; exact (M0 W1)).
          destruct (slow_walk x1); [rewrite (MA eq_refl); reflexivity| destruct (ds_match_available x1 =? 0); reflexivity]. }
      rewrite Z1. lia. }
  destruct (defl_forced_01 x0 f) as [F|F]; rewrite F in Hfo |- *.
  - split.
    + unfold za_wpre. rewrite za_W_split, En. pose proof (wpre_le (WcA x0) n 0 ltac:(lia) ltac:(lia)). lia.
    + unfold za_wpost. rewrite !za_W_split, En, E1.
      replace (WcA x0 + n - (WcA x1 + (n - u))) with (WcA x0 + u - WcA x1) by lia.
      pose proof (wpost_le (WcA x0) (WcA x1) u 0 ltac:(lia) ltac:(lia)). lia.
  - split.
    + unfold za_wpre. rewrite za_W_split, En. pose proof (wpre_le (WcA x0) n 1 ltac:(lia) ltac:(lia)). lia.
    + unfold za_wpost. rewrite !za_W_split, En, E1.
      replace (WcA x0 + n - (WcA x1 + (n - u))) with (WcA x0 + u - WcA x1) by lia.
      pose proof (wpost_le (WcA x0) (WcA x1) u 1 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma dparams_forced_01 : forall s l st, dparams_forced s l st = 0 \/ dparams_forced s l st = 1.
Proof.
  intros s l st. unfold dparams_forced.
  destruct (deflateStateCheck s); [left; reflexivity|].
  match goal with |- context [if ?c then 0 else _] => destruct c end; [left; reflexivity|].
  match goal with |- context [if ?c then defl_forced_core _ _ else 0] => destruct c end;
    [apply defl_forced_01| left; reflexivity].
Qed.

Lemma params_credit : forall x0 x1 fo, (fo = 0 \/ fo = 1) -> cs_avail_in (ds_strm x0) = 0 -> cs_avail_in (ds_strm x1) = 0 ->
  za_wpre x0 fo <= (3 * WcA x0 + 16382) / 16383 + 3
  /\ za_wpost x0 x1 fo <= (3 * WcA x0 + 16382) / 16383 - (3 * WcA x1 + 16382) / 16383 + 3.
Proof.
  intros x0 x1 fo Hfo E0 E1. split.
  - unfold za_wpre. rewrite za_W_split, E0. pose proof (wpre_le (WcA x0) 0 fo ltac:(lia) ltac:(lia)). lia.
  - unfold za_wpost. rewrite !za_W_split, E0, E1.
    replace (WcA x0 + 0 - (WcA x1 + 0)) with (WcA x0 + 0 - WcA x1) by lia.
    pose proof (wpost_le (WcA x0) (WcA x1) 0 fo ltac:(lia) ltac:(lia)). lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* DREP at the call                                                          *)
(* ------------------------------------------------------------------------- *)

(** The stream's head cells (the gz pre) and zrdA's private cells and DST give compress_fuzzer's DREP of the call state, at
    the layout with the call's input and output pointers. *)
Lemma drep_call : forall (m : mem) S ni no ao p1 p2 As Aw Ap Ah Ab (x : deflate_state) inb,
  rw_cells bsegs m S (zs_head ni (zlength inb) (cs_total_in (ds_strm x)) no ao (cs_total_out (ds_strm x)) p1 p2) ->
  (exists p3 resv, rw_cells bsegs m (S + ZSTREAM_PUB)
                     (zs_priv_cells haI (dlayA_of S As Aw Ap Ah Ab) (cs_msg (ds_strm x)) (cs_data_type (ds_strm x))
                                    (cs_adler (ds_strm x)) p3 resv)) ->
  DST haI bsegs m (dlayA_of S As Aw Ap Ah Ab) x ->
  DREP haI bsegs m (dl_io (dlayA_of S As Aw Ap Ah Ab) ni no)
       (DeflateState.set_strm x (call_strmA (ds_strm x) inb ao)).
Proof.
  intros m S ni no ao p1 p2 As Aw Ap Ah Ab x inb H (p3 & resv & HP) HD. split.
  - exists p1, p2, p3, resv. unfold zs_call_cells. apply Zh_kit.rw_cells_app. split.
    + unfold zs_head in H. cbn. rewrite !Z.add_0_r. unfold zlength in *. rewrite length_map. exact H.
    + cbn. exact HP.
  - apply DST_io. apply DST_set_strmA. exact HD.
Qed.

(** The caller's buffers as compress_fuzzer's din / dout of the call state (input read mod 256; no output yet). *)
Lemma zb8_mod256 : forall l, map (Z_to_bv 8) (map (fun v => v mod 256) l) = map (Z_to_bv 8) l.
Proof.
  intros l. rewrite map_map. apply map_ext. intros v. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap.
  replace (bv_modulus 8) with 256 by reflexivity. apply Z.mod_mod. lia.
Qed.

Lemma din_call : forall (m : mem) L ni no (inb : list Z),
  bytes_at bsegs m ni (gz_bytes inb) -> din bsegs m (dl_io L ni no) (map (fun v => v mod 256) inb).
Proof.
  intros m L ni no inb H. unfold din, gz_bytes in *. cbn.
  match goal with |- context [?f (map (fun v => v mod 256) inb)] =>
    change (f (map (fun v => v mod 256) inb)) with (map (Z_to_bv 8) (map (fun v => v mod 256) inb)) end.
  rewrite zb8_mod256. exact H.
Qed.

Lemma dout_call : forall (m : mem) L ni no (w : list Z) (x : deflate_state) inb ao,
  u8arr bsegs m no (gz_bytes w) ->
  dout bsegs m (dl_io L ni no) (gz_bytes w) (ds_strm (DeflateState.set_strm x (call_strmA (ds_strm x) inb ao))).
Proof. intros m L ni no w x inb ao H. unfold dout. cbn. exact H. Qed.

(** DREP after the call, split back into the gz layer's head cells, zrdA's private cells and DST. *)
Lemma drep_back : forall (m : mem) S ni no As Aw Ap Ah Ab (x : deflate_state),
  DREP haI bsegs m (dl_io (dlayA_of S As Aw Ap Ah Ab) ni no) x ->
  (exists p1 p2, rw_cells bsegs m S (zs_head (ni + cs_next_in (ds_strm x)) (cs_avail_in (ds_strm x)) (cs_total_in (ds_strm x))
                                            (no + Z.of_nat (length (cs_out_rev (ds_strm x)))) (cs_avail_out (ds_strm x))
                                            (cs_total_out (ds_strm x)) p1 p2))
  /\ (exists p3 resv, rw_cells bsegs m (S + ZSTREAM_PUB)
                        (zs_priv_cells haI (dlayA_of S As Aw Ap Ah Ab) (cs_msg (ds_strm x)) (cs_data_type (ds_strm x))
                                       (cs_adler (ds_strm x)) p3 resv))
  /\ DST haI bsegs m (dlayA_of S As Aw Ap Ah Ab) x.
Proof.
  intros m S ni no As Aw Ap Ah Ab x ((p1 & p2 & p3 & resv & HC) & HD).
  unfold zs_call_cells in HC. apply Zh_kit.rw_cells_app in HC. destruct HC as [H1 H2].
  split; [exists p1, p2; unfold zs_head; cbn in H1 |- *; exact H1|].
  split; [exists p3, resv; cbn in H2 |- *; exact H2|].
  exact (DST_io_back m _ x ni no HD).
Qed.

(** The output buffer after the call. *)
Lemma map_skipn_gen : forall (A B : Type) (f : A -> B) n l, map f (skipn n l) = skipn n (map f l).
Proof. intros A B f n. induction n as [|n IH]; intros [|x l]; cbn; try reflexivity. apply IH. Qed.

Lemma dout_back : forall (m : mem) L ni no (w : list Z) (c : cstrm),
  dout bsegs m (dl_io L ni no) (gz_bytes w) c -> u8arr bsegs m no (gz_bytes (lput w 0 (rev (cs_out_rev c)))).
Proof.
  intros m L ni no w c H. unfold dout, Z_drep.outv in H. unfold lput, gz_bytes in *. change (Z.to_nat 0) with 0%nat. cbn [firstn app Nat.add].
  change (firstn 0 w) with (@nil Z). cbn [app]. rewrite map_app, length_rev, map_skipn_gen. exact H.
Qed.

Section DeflA.
Context {St Cl DS IS : Type}.
Variable dx : DS -> deflate_state.
Variable sdx : DS -> deflate_state -> DS.
Variables (ds dw dp dh db : DS -> gptr).
Hypothesis DX_SDX : forall d x, dx (sdx d x) = x.
Hypothesis PTR_SDX : forall d x, ds (sdx d x) = ds d /\ dw (sdx d x) = dw d /\ dp (sdx d x) = dp d
                                 /\ dh (sdx d x) = dh d /\ db (sdx d x) = db d.

Definition gd_deflate_ofA (d : DS) (inb : list Z) (ao flush : Z) : DS * Z * list Z * Z :=
  let x0 := DeflateState.set_strm (dx d) (call_strmA (ds_strm (dx d)) inb ao) in
  let '(x1, rc) := deflate_core x0 flush in
  (sdx d x1, cs_next_in (ds_strm x1), rev (cs_out_rev (ds_strm x1)), rc).

Variable gops : gz_ops (@M St) gptr DS IS.
Hypothesis GDEFL : forall d inb ao flush, gd_deflate gops d inb ao flush = gd_deflate_ofA d inb ao flush.

Variable dinv : deflate_state -> Prop.
Local Notation zrdI := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation dblocksI := (dblocksA ds dw dp dh db).
Definition d_tinA (d : DS) : Z := cs_total_in (ds_strm (dx d)).
Definition d_toutA (d : DS) : Z := cs_total_out (ds_strm (dx d)).

Variable env : Cl -> St -> mem -> list (gptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable cfk_of : gz_callee -> nat.

(** The credit (GzCreditA: C and phi, as section variables until its instance values are settled). *)
Variable C : Z.
Variable phi : DS -> Z.
Definition psiA (d : DS) (n f : Z) : Z := phi d + 3 * fqx (dx d) n f.

(** The machine statement, and the path premise at a call (DPATH: coming conversion of
    GzDA/DA_PathBr.defl_pathg4_intro; stated at DInstance's call state from zrdA's dinv and the call's bounds). *)
Hypothesis DEFL_CPS : deflate_in_cpsG4 RT.
Hypothesis DPATH : forall (x : deflate_state) (zc : ZCall) (flush : Z),
  dinv x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 -> zc_avail_out zc < 2 ^ 31 ->
  defl_pathgA4 (zc_input zc) flush (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush)
               (DeflateState.set_strm x (cstrm_of_call zc)).

(** The target, at the instance. *)
Definition deflate_cspecA_inst : Prop :=
  deflate_cspecA gops gaddr (fun b => zrdI b) d_tinA d_toutA dblocksI env frame cl_live cl_frames RT nstep
    cpc_of cstack_of cfk_of C psiA.

Hypothesis CPC : cpc_of CDeflate = ZA_DEFLATE.
Hypothesis STK : ZA_DEFL_STACK <= cstack_of CDeflate.
Hypothesis FK : (ZA_FRAMES <= cfk_of CDeflate)%nat.
Hypothesis C1 : 1 <= C.
Hypothesis PHI : forall d, dinv (dx d) -> phi d = (3 * WcA (dx d) + 16382) / 16383.
Local Ltac phi_ok := first [ assumption | rewrite DX_SDX; assumption ].
Hypothesis DZOK : forall x, dinv x -> zstrm_okP (zstrm_of_cs (ds_strm x)).
Hypothesis DFLD : forall x, dinv x ->
  ds_sym_end x = 49149 /\ 0 <= ds_lookahead x /\ 0 <= ds_sym_next x /\ 0 <= ds_match_available x.
Hypothesis DCORE : forall x zc flush, dinv x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  let x1 := fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) in
  let rc := snd (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) in
  dinv x1 /\ 0 <= cs_next_in (ds_strm x1) <= zlength (zc_input zc)
  /\ cs_next_in (ds_strm x1) + cs_avail_in (ds_strm x1) = zlength (zc_input zc)
  /\ Z.of_nat (length (cs_out_rev (ds_strm x1))) + cs_avail_out (ds_strm x1) = zc_avail_out zc
  /\ 0 <= cs_avail_out (ds_strm x1) /\ - 2 ^ 31 <= rc < 2 ^ 31.
Hypothesis DLSF : forall x zc flush, dinv x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  slow_walk (fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush))
  = slow_walk (DeflateState.set_strm x (cstrm_of_call zc)).

Definition dlayI (S : Z) (d : DS) :=
  dlayA_of S (gaddr (ds d)) (gaddr (dw d)) (gaddr (dp d)) (gaddr (dh d)) (gaddr (db d)).

Hypothesis AF : art_facts RT.
Hypothesis ENV_MI : forall c s m O sp tp lo, env c s m O sp tp lo -> mem_inv bsegs m.
Hypothesis ENV_LIB : forall c s m O sp tp lo, env c s m O sp tp lo -> LIB_A m.

Lemma ENV_DENV : forall (Σ : rts RT) c s m O sp tp lo S ni no d b (w : list Z),
  env_A gaddr env cl_live cl_frames RT Σ c s m O sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  owned_in gaddr O ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of gaddr (dblocksI d)) ->
  dhome gaddr dblocksI O S d -> zrdI b m S d ->
  (length (rt_frames RT Σ) + ZA_FRAMES <= FRAMES_MAX)%nat -> bv_unsigned sp mod 16 = 0 ->
  bv_unsigned sp <= rt_ceil RT Σ ->
  denvA RT Σ m (dl_io (dlayI S d) ni no) (bv_unsigned sp) lo.
Proof.
  intros Σ c s m O sp tp lo S ni no d b w HE ART0 CALL OWN HOME HZ HFR HAL HCE.
  pose proof HE as (EV & _ & HLV & _).
  pose proof CALL as (STK0 & LO0 & _ & TOP0 & _).
  destruct HOME as (INC & q & n & Hq & NQ & Q1 & Q2 & QA & QN & SA).
  rewrite Forall_forall in HLV.
  assert (LQ : In (gaddr q, n) (rt_live RT Σ)) by exact (HLV (q, n) Hq).
  pose proof (af_live_range RT AF Σ m _ _ ART0 LQ) as (P0 & PE & _).
  pose proof (af_sp0_range RT AF Σ m ART0) as (_ & SP0U).
  assert (LB : forall p k, In (p, k) (dblocksI d) -> In (gaddr p, k) (rt_live RT Σ))
    by (intros p k Hin; exact (HLV (p, k) (INC _ Hin))).
  constructor.
  - exact ART0.
  - exact (ENV_MI c s m O sp tp lo EV).
  - exact STK0.
  - exact LO0.
  - exact TOP0.
  - exact HAL.
  - exact HCE.
  - intros ch Hch. unfold dchunks in Hch.
    destruct Hch as [<-|[<-|[<-|[<-|[<-|[]]]]]].
    + apply (LB (db d) 65536). unfold dblocksA. right; right; right; right; left; reflexivity.
    + apply (LB (dh d) 65536). unfold dblocksA. right; right; right; left; reflexivity.
    + apply (LB (dp d) 65536). unfold dblocksA. right; right; left; reflexivity.
    + apply (LB (dw d) 65536). unfold dblocksA. right; left; reflexivity.
    + apply (LB (ds d) 5968). unfold dblocksA. left; reflexivity.
  - right. exists (gaddr q), n. split; [exact LQ|].
    split.
    { intros Hin. apply NQ. unfold dchunks in Hin. unfold dblocksA. cbn [map fst snd].
      destruct Hin as [E|[E|[E|[E|[E|[]]]]]]; rewrite <- E.
      - right; right; right; right; left; reflexivity.
      - right; right; right; left; reflexivity.
      - right; right; left; reflexivity.
      - right; left; reflexivity.
      - left; reflexivity. }
    change (Z_drep.dl_S (dl_io (dlayI S d) ni no)) with S. unfold ZSTREAM_SIZE in Q2.
    split; [lia|]. split; [lia|]. split; [exact QA| exact QN].
  - change (Z_drep.dl_S (dl_io (dlayI S d) ni no)) with S.
    destruct (af_acc_live RT AF Σ m _ _ ART0 LQ) as (_ & ACC).
    unfold STACK_WIN in PE, LO0. unfold ZSTREAM_SIZE in Q2.
    apply zsh_of_acc; [exact SA| lia| unfold USTACK_TOP, UTOP in SP0U; cbn; lia|].
    unfold acc in ACC |- *. intros i Hi. cbn in Hi.
    destruct (ACC (S - gaddr q + i) ltac:(lia)) as (bb & B1 & B2). exists bb.
    replace (S + i) with (gaddr q + (S - gaddr q + i)) by lia. exact (conj B1 B2).
  - exact HFR.
  - exact (ENV_LIB c s m O sp tp lo EV).
Qed.

(** in_placeA's third case at the call's runtime state: the caller's stack buffer is [in_stk] (its acc survives any
    later world with the same shadow and stack base: art_acc_stack_keep). *)
Lemma in_placeA_stk : forall (Σ : rts RT) (m : mem) (sp : word) (ni n : Z),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= bv_unsigned sp ->
  bv_unsigned sp <= ni -> ni + n <= USTACK_TOP - 10 -> acc bsegs m ni n -> in_stk RT Σ (bv_unsigned sp) ni n.
Proof.
  intros Σ m sp ni n HA HS H1 H2 H3. split; [exact H1|]. split; [exact H2|].
  intros Σ' m' HA' EV ES.
  exact (art_acc_stack_keep RT AF Σ Σ' m m' ni n HA HA' EV ES ltac:(lia) ltac:(lia) H3).
Qed.

Hypothesis IO : forall (Σ : rts RT) c s m O sp tp lo S ni no d (inb w : list Z),
  env_A gaddr env cl_live cl_frames RT Σ c s m O sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo <= bv_unsigned sp - cstack_of CDeflate -> 0 < zlen w < 2 ^ 31 -> zlen inb < 2 ^ 31 ->
  (inb = [] \/ ni + zlen inb <= no \/ no + zlen w <= ni) ->
  owned_in gaddr O ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of gaddr (dblocksI d)) ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of gaddr (dblocksI d)) no (zlen w) ->
  in_placeA gaddr dblocksI O sp S ni d inb m ->
  dlay_below (dl_io (dlayI S d) ni no) lo (bv_unsigned sp)
  /\ dio_sep haI (dl_io (dlayI S d) ni no) (zlength (map (fun v => v mod 256) inb)) (Z.of_nat (length (gz_bytes w))) lo
       (bv_unsigned sp)
  /\ (map (fun v => v mod 256) inb = [] \/ in_chunk (rt_live RT Σ) ni (zlength (map (fun v => v mod 256) inb))
      \/ in_stk RT Σ (bv_unsigned sp) ni (zlength (map (fun v => v mod 256) inb)))
  /\ (gz_bytes w = [] \/ in_chunk (rt_live RT Σ) no (Z.of_nat (length (gz_bytes w)))).

Lemma dcall_wfA : forall x inb ao, dinv x -> 0 <= ao < 2 ^ 31 -> zlength inb < 2 ^ 31 ->
  dcall_wf (dcallA (ds_strm x) inb ao).
Proof.
  intros x inb ao HI Ha Hn. unfold dcall_wf, dcallA; cbn [zc_strm zc_avail_out zc_input].
  split; [exact (DZOK x HI)|]. split; [lia|]. split; [unfold zlength in *; rewrite length_map; lia|].
  unfold bytes_okP. apply Forall_forall. intros v Hv. apply in_map_iff in Hv as (u & <- & _).
  pose proof (Z.mod_pos_bound u 256 ltac:(lia)). lia.
Qed.

Lemma WcA_set : forall x c, WcA (DeflateState.set_strm x c) = WcA x.
Proof. reflexivity. Qed.

Lemma fqx_set : forall x c n f, fqx (DeflateState.set_strm x c) n f = fqx x n f.
Proof. reflexivity. Qed.

(** The entry half: call_contract_Ar's entry facts give DEFL_CPS's premises at the call state [x0] and the
    layout [dl_io (dlayI S d) ni no]. *)
Lemma defl_entry : forall O S ni no flush d b (inb w : list Z) p1 p2
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) c s lo (Σ : rts RT) PMc,
  0 <= flush <= Z_BLOCK -> 0 < zlen w < 2 ^ 31 -> zlen inb < 2 ^ 31 ->
  (inb = [] \/ ni + zlen inb <= no \/ no + zlen w <= ni) ->
  owned_in gaddr O ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of gaddr (dblocksI d)) ->
  dhome gaddr dblocksI O S d ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of gaddr (dblocksI d)) no (zlen w) ->
  env_A gaddr env cl_live cl_frames RT Σ c s m O sp tp lo ->
  rw_cells bsegs m S (zs_head ni (zlen inb) (d_tinA d) no (zlen w) (d_toutA d) p1 p2) ->
  zrdI b m S d -> bytes_at bsegs m ni (gz_bytes inb) -> u8arr bsegs m no (gz_bytes w) ->
  a0 = wz S -> a1 = gzw flush -> in_placeA gaddr dblocksI O sp S ni d inb m ->
  lo <= bv_unsigned sp - cstack_of CDeflate -> bv_unsigned sp mod 16 = 0 -> FP.frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + cfk_of CDeflate <= FRAMES_MAX)%nat ->
  C * zlen inb + psiA d (zlen inb) flush <= rt_credit RT Σ ->
  let x0 := DeflateState.set_strm (dx d) (call_strmA (ds_strm (dx d)) inb (zlen w)) in
  let L := dl_io (dlayI S d) ni no in
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc ZA_DEFLATE m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L (gz_bytes w) lo (bv_unsigned sp))
            (za_wpost x0 (fst (deflate_core x0 flush)) (defl_forced_core x0 flush)) m
            (fun v m' => v = wz (snd (deflate_core x0 flush) mod 2^64)
                         /\ DREP haI bsegs m' L (fst (deflate_core x0 flush))
                         /\ dout bsegs m' L (gz_bytes w) (ds_strm (fst (deflate_core x0 flush))))).
Proof.
  intros O S ni no flush d b inb w p1 p2 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 F fc m c s lo Σ PMc Hfl Hw Hinb Hov OWN HOME DJN HE HH HZ HB HU E0 E1 HIP Hlo Hal HF0 FDO MST ART0 CALL HCEIL HFRM
    HCR x0 L.
  pose proof HE as (_ & HTP & _).
  destruct (IO Σ c s m O sp tp lo S ni no d inb w HE ART0 CALL Hlo Hw Hinb Hov OWN DJN HIP) as (BEL & SEP & IC & OC).
  assert (DENV : denvA RT Σ m L (bv_unsigned sp) lo).
  { apply (ENV_DENV Σ c s m O sp tp lo S ni no d b w HE ART0 CALL OWN HOME HZ); [lia| exact Hal| exact HCEIL]. }
  pose proof HZ as HZ'. unfold zrdA, zrdfA_of, zrdA_of in HZ'. cbv zeta in HZ'. destruct HZ' as ((PR & DSTd & DI) & _).
  assert (Hn : zlength (map (fun v => v mod 256) inb) = zlen inb) by (unfold zlength, zlen; rewrite length_map; reflexivity).
  assert (Hwl : Z.of_nat (length (gz_bytes w)) = zlen w) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  assert (DW : dcall_wf (dcallA (ds_strm (dx d)) inb (zlen w))) by (apply dcall_wfA; [exact DI| lia| unfold zlength; exact Hinb]).
  assert (DP : defl_pathgA4 (map (fun v => v mod 256) inb) flush (deflate_core x0 flush) x0)
    by exact (DPATH (dx d) (dcallA (ds_strm (dx d)) inb (zlen w)) flush DI DW Hfl ltac:(unfold dcallA; cbn [zc_input]; rewrite Hn; exact Hinb)
                    ltac:(unfold dcallA; cbn [zc_avail_out]; lia)).
  destruct (DCORE (dx d) (dcallA (ds_strm (dx d)) inb (zlen w)) flush DI DW Hfl ltac:(unfold dcallA; cbn [zc_input]; rewrite Hn; exact Hinb)
              ltac:(unfold dcallA; cbn [zc_avail_out]; lia)) as (DI1 & NI1 & NA1 & OL1 & AO1 & RC1).
  change (zc_input (dcallA (ds_strm (dx d)) inb (zlen w))) with (map (fun v => v mod 256) inb) in NI1, NA1.
  change (zc_avail_out (dcallA (ds_strm (dx d)) inb (zlen w))) with (zlen w) in OL1.
  rewrite Hn in NI1, NA1.
  change (DeflateState.set_strm (dx d) (cstrm_of_call (dcallA (ds_strm (dx d)) inb (zlen w)))) with x0 in *.
  pose proof (DLSF (dx d) (dcallA (ds_strm (dx d)) inb (zlen w)) flush DI DW Hfl
                ltac:(unfold dcallA; cbn [zc_input]; rewrite Hn; exact Hinb) ltac:(unfold dcallA; cbn [zc_avail_out]; lia)) as LSF.
  change (DeflateState.set_strm (dx d) (cstrm_of_call (dcallA (ds_strm (dx d)) inb (zlen w)))) with x0 in LSF.
  destruct (call_credit (map (fun v => v mod 256) inb) x0 flush (zlen inb) (cs_next_in (ds_strm (fst (deflate_core x0 flush))))
              DP ltac:(cbn; exact Hn) ltac:(lia) ltac:(lia) LSF) as [CR1 _].
  destruct (DFLD (dx d) DI) as (SE & LA & SN & MA).
  apply (DEFL_CPS Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F (Fcsr0.mkFc fc HF0) m
           L x0 flush (map (fun v => v mod 256) inb) (gz_bytes w) lo).
  - exact FDO.
  - exact MST.
  - exact E0.
  - rewrite E1. unfold gzw. rewrite Z.mod_small; [reflexivity|].
    destruct Hfl as [H0 H1]. split; [exact H0|]. eapply Z.le_lt_trans; [exact H1| reflexivity].
  - exact HTP.
  - exact (drep_call m S ni no (zlen w) p1 p2 (gaddr (ds d)) (gaddr (dw d)) (gaddr (dp d)) (gaddr (dh d)) (gaddr (db d))
             (dx d) inb ltac:(unfold d_tinA, d_toutA in HH; unfold zlength; exact HH) PR DSTd).
  - exact (din_call m (dlayI S d) ni no inb HB).
  - exact (dout_call m (dlayI S d) ni no w (dx d) inb (zlen w) HU).
  - exact DENV.
  - lia.
  - unfold ZA_DEFL_COSTG. unfold psiA in HCR. rewrite PHI in HCR by phi_ok. rewrite WcA_set in CR1. rewrite fqx_set in CR1.
    assert (0 <= zlen inb) by (unfold zlen; lia). nia.
  - exact BEL.
  - rewrite Hwl in SEP |- *. exact SEP.
  - exact IC.
  - exact OC.
  - exact Hfl.
  - exact SE.
  - exact LA.
  - exact SN.
  - exact MA.
  - exact DP.
  - (* io_in: the call's avail_in is the input's length *)
    intros HA0.
    first [ assert (Ex : cs_avail_in (ds_strm x0) = zlength (map (fun v => v mod 256) inb)) by reflexivity
          | assert (Ex : cs_avail_in (ds_strm x0) = zlength inb) by reflexivity ].
    unfold zlength, zlen in *. rewrite ?length_map in *. lia.
  - apply Nat2Z.inj_le. rewrite Hwl. lia.
Qed.

(** The exit half's laws.
    - DLIVE .. DBUF: the model's facts about the return code and the stream flag at [dinv] (the instance: GzW/DSpecsI's
      dinvq_live, dinvq_fin_all_in, dinvq_rc4 with dinvq_no_se, dinvq_all_in, dinvq_buf_error).
    - LAW_KEEP: GzContractsB's [law_A_keep] at the instance.
    - W_CLIENT: a client byte outside the owned blocks is outside deflate's write set (the free stack is not client
      memory; the stream, the five blocks and the output buffer are owned).
    - KX_KEEP: the caller's kept intervals ([kx_off], apart from the stream, the output and the blocks) are client
      bytes outside the write set, so the runtime keeps them. *)
Hypothesis GRET : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis DLIVE : forall x zc flush, dinv x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 -> ds_status x <> FINISH_STATE -> flush <> Z_FINISH ->
  ds_status (fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush)) <> FINISH_STATE.
Hypothesis DFIN : forall x zc flush, dinv x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  ds_status (fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush)) = FINISH_STATE ->
  (ds_status x <> FINISH_STATE \/ zc_input zc = []) ->
  cs_next_in (ds_strm (fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush))) = zlength (zc_input zc).
Hypothesis DRC : forall x zc flush, dinv x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 -> (ds_status x <> FINISH_STATE \/ flush = Z_FINISH) ->
  snd (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) = Z_OK
  \/ snd (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) = Z_STREAM_END
  \/ snd (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) = Z_BUF_ERROR.
Hypothesis DALL : forall x zc flush, dinv x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  (snd (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) = Z_OK
   \/ snd (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) = Z_STREAM_END) ->
  Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush)))))
    < zc_avail_out zc ->
  cs_next_in (ds_strm (fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush))) = zlength (zc_input zc).
Hypothesis DBUF : forall x zc flush, dinv x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK ->
  zlength (zc_input zc) < 2 ^ 31 -> zc_avail_out zc < 2 ^ 31 ->
  snd (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) = Z_BUF_ERROR -> ds_status x <> FINISH_STATE ->
  0 < zc_avail_out zc -> zc_input zc = [].
Hypothesis LAW_KEEP : law_A_keep gaddr env frame cl_live cl_frames RT.
(** W_CLIENT, proved from the runtime's facts: a client byte (at the runtime's view) outside the owned blocks is
    outside deflate's write set.  The free stack [lo, sp) holds no client byte (the image's statics lie below the
    stack; every live chunk, fake frame and frame shadow ends below [rt_sp0 - STACK_WIN <= lo]); the stream, the
    five blocks and the output buffer are owned. *)

Lemma outside_notin : forall W a l h, outside W a -> In (l, h) W -> ~ (l <= a < h).
Proof.
  induction W as [|[l0 h0] W IH]; intros a l h Ho Hin; [destruct Hin|].
  cbn in Ho. destruct Hin as [E|Hin].
  - inversion E; subst. intros Hr. destruct Ho as [Hx _]. lia.
  - destruct Ho as [_ Ho]. exact (IH a l h Ho Hin).
Qed.

Lemma outside_intro : forall W a, (forall l h, In (l, h) W -> ~ (l <= a < h)) -> outside W a.
Proof.
  induction W as [|[l0 h0] W IH]; intros a H; cbn; [exact I|].
  split; [pose proof (H l0 h0 (or_introl eq_refl)); lia| apply IH; intros l h Hin; exact (H l h (or_intror Hin))].
Qed.

Lemma w_client : forall (Σ : rts RT) (m : mem) O sp lo S ni no d (w : list Z),
  ART RT Σ m -> call_ok RT Σ m sp lo ->
  owned_in gaddr O ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of gaddr (dblocksI d)) ->
  forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
  outside (fp_of gaddr O) (bv_unsigned a) ->
  outside (slow_W (dl_io (dlayI S d) ni no) (gz_bytes w) lo (bv_unsigned sp)) (bv_unsigned a).
Proof.
  intros Σ m O sp lo S ni no d w ART0 CALL OWN a HA Ho.
  pose proof CALL as (_ & LO0 & _ & _ & _).
  pose proof (af_sp0_win RT AF Σ m ART0) as W0.
  assert (NS : ~ (lo <= bv_unsigned a < bv_unsigned sp)).
  { intros Hr. unfold STACK_WIN in LO0.
    destruct HA as [H|[H|[H|[H|H]]]].
    - lia.
    - pose proof (client_static_range _ H). lia.
    - destruct H as (p & n & Hin & Ha). pose proof (af_live_range RT AF Σ m p n ART0 Hin) as (_ & E & _).
      unfold STACK_WIN in E. lia.
    - destruct H as (f & k & Hin & Ha). pose proof (af_frames_range RT AF Σ m f k ART0 Hin) as (_ & E & _).
      unfold STACK_WIN in E. pose proof (fs_size_pos k). lia.
    - destruct H as (f & k & Hin & Ha). pose proof (af_frames_range RT AF Σ m f k ART0 Hin) as (F0 & E & _).
      unfold STACK_WIN in E. pose proof (fs_size_pos k). unfold shad, SHB in Ha. pose proof (Z.div_le_mono (f + fs_size k) (rt_sp0 RT Σ - 8388608) 8 ltac:(lia) E) as D1.
      pose proof (Z.mul_div_le (rt_sp0 RT Σ - 8388608) 8 ltac:(lia)) as D2. lia. }
  unfold owned_in in OWN. rewrite Forall_forall in OWN.
  assert (OWS : forall l h, In (l, h) ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of gaddr (dblocksI d)) ->
                  ~ (l <= bv_unsigned a < h)).
  { intros l h Hin Hr. destruct (OWN (l, h) Hin) as (lo' & hi' & Hin' & L1 & H1).
    apply (outside_notin _ _ _ _ Ho Hin'). cbn [fst snd] in *. lia. }
  assert (Hwl : Z.of_nat (length (gz_bytes w)) = zlen w) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  apply outside_intro. intros l h Hin.
  unfold slow_W in Hin. cbn [In] in Hin.
  destruct Hin as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; inversion E; subst l h; clear E.
  - exact NS.
  - intros Hr. apply (OWS S (S + ZSTREAM_SIZE) (or_introl eq_refl)). cbn in Hr. unfold ZSTREAM_SIZE. lia.
  - intros Hr. apply (OWS (gaddr (ds d)) (gaddr (ds d) + 5968)).
    { unfold fp_of, dblocksA. cbn [map fst snd In]. right; right; left; reflexivity. }
    change (Z_drep.dl_As (dl_io (dlayI S d) ni no)) with (gaddr (ds d)) in Hr. lia.
  - intros Hr. apply (OWS (gaddr (dw d)) (gaddr (dw d) + 65536)).
    { unfold fp_of, dblocksA. cbn [map fst snd In]. right; right; right; left; reflexivity. }
    change (Z_drep.dl_Aw (dl_io (dlayI S d) ni no)) with (gaddr (dw d)) in Hr. lia.
  - intros Hr. apply (OWS (gaddr (dp d)) (gaddr (dp d) + 65536)).
    { unfold fp_of, dblocksA. cbn [map fst snd In]. right; right; right; right; left; reflexivity. }
    change (Z_drep.dl_Ap (dl_io (dlayI S d) ni no)) with (gaddr (dp d)) in Hr. lia.
  - intros Hr. apply (OWS (gaddr (dh d)) (gaddr (dh d) + 65536)).
    { unfold fp_of, dblocksA. cbn [map fst snd In]. right; right; right; right; right; left; reflexivity. }
    change (Z_drep.dl_Ah (dl_io (dlayI S d) ni no)) with (gaddr (dh d)) in Hr. lia.
  - intros Hr. apply (OWS (gaddr (db d)) (gaddr (db d) + 65536)).
    { unfold fp_of, dblocksA. cbn [map fst snd In]. right; right; right; right; right; right; left; reflexivity. }
    change (Z_drep.dl_Ab (dl_io (dlayI S d) ni no)) with (gaddr (db d)) in Hr. lia.
  - intros Hr. apply (OWS no (no + zlen w) (or_intror (or_introl eq_refl))).
    change (Z_drep.dl_NO (dl_io (dlayI S d) ni no)) with no in Hr. rewrite Hwl in Hr. lia.
Qed.
(** KX_KEEP, proved: a byte of a kept interval is client memory (an owned block's, which is a live chunk, or the
    caller's stack at or above sp) outside deflate's write set (below lo or at or above sp, and apart from the
    stream, the output and the blocks by disj_all); above the user stack top nothing is mapped. *)
Lemma disjoint_from_notin : forall W b n l h x, disjoint_from W b n -> In (l, h) W -> b <= x < b + n -> ~ (l <= x < h).
Proof.
  induction W as [|[l0 h0] W IH]; intros b n l h x D Hin Hx; [destruct Hin|].
  cbn in D. destruct D as [D0 D]. destruct Hin as [E|Hin].
  - inversion E; subst. lia.
  - exact (IH b n l h x D Hin Hx).
Qed.

Lemma notout_in : forall W a, ~ outside W a -> exists l h, In (l, h) W /\ l <= a < h.
Proof.
  induction W as [|[l0 h0] W IH]; intros a H; cbn in H; [exfalso; apply H; exact I|].
  destruct (Z_lt_le_dec a l0) as [A|A]; [| destruct (Z_lt_le_dec a h0) as [B|B]].
  - destruct (IH a) as (l & h & Hin & Hr); [intros Ho; apply H; split; [lia| exact Ho]|].
    exists l, h. split; [right; exact Hin| exact Hr].
  - exists l0, h0. split; [left; reflexivity| lia].
  - destruct (IH a) as (l & h & Hin & Hr); [intros Ho; apply H; split; [lia| exact Ho]|].
    exists l, h. split; [right; exact Hin| exact Hr].
Qed.

Lemma kx_keep : forall (Σ : rts RT) c s (m m' : mem) O sp tp lo S ni no d (w : list Z) Kx,
  env_A gaddr env cl_live cl_frames RT Σ c s m O sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  mem_inv bsegs m -> mem_inv bsegs m' ->
  disj_all ((S, S + ZSTREAM_PUB) :: (no, no + zlen w) :: dstate_fp gaddr dblocksI S d) Kx -> kx_off gaddr O sp Kx ->
  wmono bsegs m m' ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
             (slow_W (dl_io (dlayI S d) ni no) (gz_bytes w) lo (bv_unsigned sp)) m m' ->
  keeps bsegs Kx m m'.
Proof.
  intros Σ c s m m' O sp tp lo S ni no d w Kx HE ART0 CALL MI MI' DJ KX WM PRES x Hx.
  split; [| apply WM].
  pose proof HE as (_ & _ & HLV & _).
  pose proof CALL as (_ & LO0 & _ & _ & _).
  destruct (notout_in Kx (bv_unsigned x) Hx) as (l & h & Hin & Hr).
  unfold disj_all in DJ. rewrite Forall_forall in DJ. pose proof (DJ (l, h) Hin) as DJi. cbn [fst snd] in DJi.
  unfold kx_off in KX. rewrite Forall_forall in KX. pose proof (KX (l, h) Hin) as KXi. cbn [fst snd] in KXi.
  destruct (Z_lt_le_dec (bv_unsigned x) USTACK_TOP) as [Hu|Hu].
  2: { rewrite (mem_inv_none_above m' x MI' Hu), (mem_inv_none_above m x MI Hu). reflexivity. }
  assert (CL : aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned x)
               /\ (bv_unsigned x < lo \/ bv_unsigned sp <= bv_unsigned x)).
  { destruct KXi as [OWi|SPi]; [| split; [left; lia| right; lia]].
    unfold owned_in in OWi. rewrite Forall_forall in OWi.
    destruct (OWi (l, h) (or_introl eq_refl)) as (lo' & hi' & Hin' & L1 & H1). cbn [fst snd] in L1, H1.
    unfold fp_of in Hin'. apply in_map_iff in Hin' as ([p n] & E & Hpn). cbn [fst snd] in E. inversion E; subst lo' hi'.
    clear E. rewrite Forall_forall in HLV. pose proof (HLV (p, n) Hpn) as L2. cbn [fst snd] in L2.
    pose proof (af_live_range RT AF Σ m _ _ ART0 L2) as (_ & E2 & _). unfold STACK_WIN in E2, LO0.
    split; [right; right; left; exists (gaddr p), n; split; [exact L2| lia]| left; lia]. }
  destruct CL as [CL NS].
  apply PRES; [exact CL|].
  assert (W1 : forall l' h', In (l', h') ((S, S + ZSTREAM_PUB) :: (no, no + zlen w) :: dstate_fp gaddr dblocksI S d) ->
                 ~ (l' <= bv_unsigned x < h')).
  { intros l' h' Hin'. exact (disjoint_from_notin _ l (h - l) l' h' (bv_unsigned x) DJi Hin' ltac:(lia)). }
  assert (Hwl : Z.of_nat (length (gz_bytes w)) = zlen w) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  apply outside_intro. intros l' h' Hin'.
  unfold slow_W in Hin'. cbn [In] in Hin'.
  destruct Hin' as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; inversion E; subst l' h'; clear E.
  - lia.
  - intros Hr'. cbn in Hr'. destruct (Z_lt_le_dec (bv_unsigned x) (S + ZSTREAM_PUB)) as [A|A].
    + apply (W1 S (S + ZSTREAM_PUB) (or_introl eq_refl)). lia.
    + apply (W1 (S + ZSTREAM_PUB) (S + ZSTREAM_SIZE)); [unfold dstate_fp; right; right; left; reflexivity|].
      unfold ZSTREAM_PUB, ZSTREAM_SIZE in *. lia.
  - intros Hr'. apply (W1 (gaddr (ds d)) (gaddr (ds d) + 5968)).
    { unfold dstate_fp, fp_of, dblocksA. cbn [map fst snd In]. right; right; right; left; reflexivity. }
    change (Z_drep.dl_As (dl_io (dlayI S d) ni no)) with (gaddr (ds d)) in Hr'. lia.
  - intros Hr'. apply (W1 (gaddr (dw d)) (gaddr (dw d) + 65536)).
    { unfold dstate_fp, fp_of, dblocksA. cbn [map fst snd In]. right; right; right; right; left; reflexivity. }
    change (Z_drep.dl_Aw (dl_io (dlayI S d) ni no)) with (gaddr (dw d)) in Hr'. lia.
  - intros Hr'. apply (W1 (gaddr (dp d)) (gaddr (dp d) + 65536)).
    { unfold dstate_fp, fp_of, dblocksA. cbn [map fst snd In]. right; right; right; right; right; left; reflexivity. }
    change (Z_drep.dl_Ap (dl_io (dlayI S d) ni no)) with (gaddr (dp d)) in Hr'. lia.
  - intros Hr'. apply (W1 (gaddr (dh d)) (gaddr (dh d) + 65536)).
    { unfold dstate_fp, fp_of, dblocksA. cbn [map fst snd In]. right; right; right; right; right; right; left; reflexivity. }
    change (Z_drep.dl_Ah (dl_io (dlayI S d) ni no)) with (gaddr (dh d)) in Hr'. lia.
  - intros Hr'. apply (W1 (gaddr (db d)) (gaddr (db d) + 65536)).
    { unfold dstate_fp, fp_of, dblocksA. cbn [map fst snd In]. right; right; right; right; right; right; right; left; reflexivity. }
    change (Z_drep.dl_Ab (dl_io (dlayI S d) ni no)) with (gaddr (db d)) in Hr'. lia.
  - intros Hr'. apply (W1 no (no + zlen w) (or_intror (or_introl eq_refl))).
    change (Z_drep.dl_NO (dl_io (dlayI S d) ni no)) with no in Hr'. rewrite Hwl in Hr'. lia.
Qed.

Theorem gA_deflate_cspecA : deflate_cspecA_inst.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_GzDeflB ()) [] "#B:jp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp'2p'3p'4p'5g0000S10g000PS11g0010S12g002MS13O2S14O1S15Q13!s%+p,2DSg002kS16Q10Q13O1!s--g003KS17g003nS18g004LS19Q!s%$g0051S1:O1O1S1;O1S1<!s2%=O1S1>Q1>!sr$1!t;%O2S1?O1S1@g005VS1Ag0061S1Bg006MS1Cf7O2Q1Bf7g006kO2O2g008IS1Dg008cS1EQ16f6g009=S1FO3Q1EQ13f8g009]S1GO3O2Q!s~$;<S1HQ1Cg00;XS1IQ13f5O2S1JO2Q1HQ1Jg00=3S1Kg00=PS1L!uJ$!uB&MQ1Lg00=nS1NQ!s%,!sD&OO1S1PO1S1QO1S1RO2S1SO2!t#&!t9$7O2S1TQ1SO2Q1D!tu$!vs%!tz$>SS1U!s5$O3!sE$Bg00?3S1Vf=!sg&8O2O2S1Wf<!v1$Q1Vf<Q1TO2f=O2!v8&?Pg00A4S1XQ1?g00ATS1Y!w2%f?Q1Vf?g00B4S1ZO2O4Q!sM$Q!sH+=Q1WO4g00CUQ12!xx'E:S1[g00FXS1\!s;$!sC%dsp,2dwp,2dpp,2dhp,2dbO7S1]f?f;O6O3O!w$$g00H<Q12Q1[fA!tB3@Q1Vf@g00I`S1^!td7>Q1Vf>!u{&9!ua$4g00KBS1_!s|%Q!tfFf<O8O3!s$$4g00L]!uX'!sf$]fBfAf=O7g00N!tr4!w2$BQ!tm'!tDO>!tD%f@!u6&;O2O3Q17Q18Q!|C'Q1<O1S1`O1S1aO1S1bO1S1cO1S1dQ!s%|g00Oe!tU$N!{N/eO1Q1dO2S1f!tu'a!s@%g!s[%PQQ!~'%hpB1000S1ip,2Clp,2StQ13g00Q3S1jp,2RTO1g00RNS1kp-0!sV%g00SDS1lg00T9S1m!s^&2!sk$Q1[p,3envp,7cl_livep,9cl_frames!sz$f2f5f4f6flfVfTf3O@!~>%U\S1ng00W:S1of7flg00XWS1pfk!wC&f!zJ$Z4S1qfhO1fj!s>&e!s>$[]S1r!s>$dfcO8O4!s}%]GS1s!xW'!tn$2dx!x_<p,4dinvfgf7flfhO>!sk%^gS1tQ!te$kg00`DS1uffO1!t3'abS1v!sF%jQ1ufe!sA&Q1EQ1dfOg00c<S1wQ1cfl!yY%!sB'Ng00cbS1xfi!#3C$Ag00eAS1y!{H2mfWflfkfhfff7O;g00fiS1z!}O&mfWfbO5!#3P$!s$'g00hKS1{!{t$?!#7]'p-0f0Q1HQ1Cf0O2S1|!tD%hlS1}Q1of<f2f1!|v$jES1~!w}%8!s;%O2!xv%i201xi211Bi221nn2001120000120121122i233patpB0123!}K3l!x'&g!}K%UQ1?O1S20O3O3Q1Bf6g00kfS21g00lCS22Q1cfYO2p,9cstack_ofg00lmS23O1!#7R$E!z~%nTS24Q!sX%ZO2Q1LQ!}T$25O2Q1CO3g00o4S26f<O1g010Lf7!s/$1mf8!s/$3NS27!um%:f>O3g014i!s6%;f?f_f<O5Q1B!t2&`O2g016H!sG%<!w@%17gS28g018AS29g018XS2:!wJ%g0198S2;O2S2<g019WS2=!sd%=O2O2p,6cfk_ofQ!uR%g01;8S2>!#9/&g01<ZS2?p,1C!ve&qO2S2@!sQ$=7S2AfsQ2@ftO3!s9$>^S2B!t/%>!vI%!sm&@?S2CQ2:Q1?g01@_S2D!sM%?!yX$1Q2Cg01B>S2E!tW&B]S2F!s0$D=S2G!sT%@f?Q1Eg01EYS2Hg01F`S2Ifefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEp,6cpc!v#'fDOSO2f>O5g01H@S2J!vm$1Q11!|7&3O2S2K!#=0&O2S2L!s;&Mg01H^S2Nfvft!vR&sO2S2OfwO4S2PQ!sI$JOS2QQ1og01KmS2Rp,5nstepg01MJS2S!#5D$!sQ$NlS2Tg01PFS2U!s>$O1!}i'p,2ISp,4gopsQ2Mf0O7fDQ2M!#6'%lg01Q_S2VQ!#6f'!s0/AQ!vv'0Q1kg01R9S2WpB0000Q2H!}c$1RUS2XQ1o!#6~1!#76U1O9S2Yp,5!s;$Q2Mflfkfjfi!x-$!wv7JfIfKfHQ20fvQ2Mp+01C!tm'!uZ'iQ1dQ11Q!wH$p-0f3!s4$!wc+p-0f!x$/!s6&!#5m&6Q1xf4O1O3S2Z!uh%T8S2[f4!v@%1A!{&$!#4o$2\Q1Bf0!xE%p+01EO2S2]!{P%!sO%!x_$2O2S2^!sM,D!sH+EQ15!#>OG1O8S2_!sQGp+01GO8!#8:$2VQ!#Gd$!s/+1nQ1of9p+01MQ1pQ1Vp+01Lf2O2Q21!tr,GO2S2`!s=$1qf3O1!sP&K!uJ&4O2S2a!s[2FO2S2bQ!s>$1rf3O1f1f0O8O4i243p2'pB0124O2i253p1!s5%5!v&&!#:g$p+01IQ1ug01UZS2c!vN$Q1Cf2O3O1O4!u@$6!s%$AQ!#<PU0f8!ug'!#<S$1W5S2d!#7k$!tK&GO!uf$EQ16p+01HQ1FO3S2e!s9%f2!s6&f!#:0$!s+%!x='6f0g01WNS2gO3S2hQ1DQ!s`&!z?&+01GQ!#I+'!#96&f3!ve,HO2S2iO3S2j!t14!#Iy$3f5g01WnS2kO3S2l!s>1YIS2mO3S2n!s;-ZlS2oO3S2pO!zN$q!su&2lQ2nO2S2rQ1HQ2aQ2bO2Q!tH22p!u;5H!u;,S2s!sU/!#>H+i262b!xU%6O!#>b/O2i272p0i282d'i294used!#=e%700!#=b$8129i2:1pi2;4outb!sG&:!sG'712;i2<1ri2=2rc!sE&<!sE':12=i2>3a0!tS%>i2?2m!s2%?!#3A$!s2$<f4f3f0ORg01\NS2t!#4Q%!#<X%kO2fHfKg01^0S2uf0O1O6O2i2@3ms!st%@f1O5!xs'0Q2<O1S2vQ!#<N&0O2S2w!s5+F!#Bk'BQ1VQ21Q!#;n&!|Q$x!s;$!#<V-yO2S2yO2Q2Af{Q2yf|O3!#3L$!#5A%!yY&!#5A-Q13!#5A/!s6&!t$+!}p/@O2!tr%z!t2%1Q2zp+01CO3O2i2A2y1!vz&A!#BI&!wb%B1yi2C2y2!sE&B!sE'A12Ci2D2y0!w[0012B12DO2!uh+!tE${!#5g+3g01^nS2|!sE-}Q!s5'F!#FE->g01`LS2~!sQ,30Q!s5'!sQ+28!#?Q$Q!#?L&!sO$1O2S32Q29!sC2FO2S33O2Q2EO!#B1$ajS34!#N|%33Q3!{e$A!s'$O!{=0i2E3Σ!y#%EO2i2F3cf!s5%Fi2G2!yB&G!z2%S35f@O:!s3$:Q2JQ!#=f%Q2MO2S36g01cQS37!s;'Q2PO3Q36Q2QQ1oQ!#>d+Q!#>_+f0fDQ!s~%i2H1m!t'$Hg01dmS38Q13!#@i0Q13!#>3'Bf!vs$2HQ2Ifgff!#A}a0fFOSO2f@O5i2I1z!tX$If0g01eIS39p,3CPCO6!tN+Af@!tN,!tLcFQ39fE!tO$?!}N&nQ1ofFf{Q1pfz!|e&uO2S3:Q1qfwO1fy!s<&t!#:]$wO1fsfr!#O:%!#9cVvfFf{fwO>!sf$t!tO%zQ1ufu!#Nh'v!s<%yQ1uft!#N~0^Q!#Ny${!#Ny0]Q1xfx!#Nt%Q!#No3|fff{fzfwfufFO;Q!#Nj'|fffq!#Nj0!ya?Q!z8/NfxfvQ3:fyO4O3fE!#E',Q!#D~HQ!#Dy0Q!#Dt5!#D<0m!#D>%ffe!xi8KfJfLfIQ20fw!#D<%D!#D<k2Z!s+$!#C~-!#Ct&2bO!#Cg+2^Q2]!#CS-!#C'LH!#C'GN!#C'+M!#C'&2i!#Bv4LQ!#Bl&2`!#B_6!#BX&!#BQ9JQ1uQ!#BL$E!#BLtM!#BL%Q!#BG-J!#BG3I!#B7$3;Q!#B:4!#B$$3;Q2s!#Ai6IO2S3<O3S3=!s`4q!s+$!#@m'`O2Q!sL22pQ3;!#@m1I!#@m+!#@j8!#@d8!#@P6!#@C6!#@86!#@1$!#@'<Q!#?~2lO2fIfLQ!#?y+!#?r32vQ!#?^,G!#?^;GO2!#?[3zO2S3>!#>O$|Q3>f}!#?[pA!#?[%3?!#?[&3?!}}$O3!vg+!#?U/!#?J6!#?D:!#?8-Q!#?#,G!#?#/Q!#>n,G!#>n,!#>W6GO2S3@!#>W'Q!#>R+@!#>R%B!s'$!#>R0!#>K&!#>D$!#>>-fAO:f!~K'Hf}Q1pf|!wA&w!~>%yO1f{!s9&v!~2%yO1fuft!#:4]yfIf~fz!#:4-If}Q1ufx!#:40If|Q1ufw!#:40a!#:4%~!#:40`Q1xf{!#:4:p+01@fif~f}fzfxfI!#:7,!sB't!#::1!uTYzfJ!sw%{!uW/Jf~Q1ufy!uW1J!um3!u@$b!uW%!sl$!uZ1aQ1xf|!uZ?Afj!tL%~f{fyfJ!u]2Afjfu!u]/!#<oM|fzQ2yf}O4O3fI!#<o~!#<o%qfpfofnfjfi!#Bb7OfNfPfMQ20f{!#<o%H!#<o~!#<o&!#3F'JO2S3AO!#<|/3<!#<|XL!#<|GR!#<|+Q!#Y%3LO2!#=-4PQ!#Xt3KO2S3B!#=;UN!#=;+I!#=;tQ!#=;6N!#=;3M!#=;%C!#=;<C!#<91L!#X=@MO2S3DO3S3E!#=RA3BO2Q!sL22p!t?5M!#=R~!#=RipO2fMfP!#=RLK!#=R;K!#=R5~O2S3FO2Q2!#Q_$Q3Fp+01B!#=Xg2]!#=N$G!#=N'Gp+01H!#=N~K!#=N;K!#=NA!|~$H!#=N6H!#=N%!v9$F!#=NKEO:f0!|xW|fL!wK$f}!#::-M!s:$Q1uf|!#:=0!s?$AQ1uf{!#:@0e!#:@+C!#:@0dQ1xp+01@!#:C>Dfm!sa$!tZ%~f|fM!#:F1Dfmfx!#:F/!t|+N!sa$Q1uf}!t|1N!u=6!tb$f!t|,D!t|1e!t|&A!t|?Efn!sa$!u%+@f}fN!u#2Efnfy!u#,!#<EL!tM$f~!|D&}O2!u<$O4O3fM!#<R~!#<R%uftfsfrfnfm!#X>7SfRfTfQQ20!up$!#<U%L!#<U~!#<U3NO2S3IO!#<U0D!#<UXP!#<UGV!#<U+U!#<U3P!#<U6T!#<U4OO2S3J!#<UUR!#<U+M!#<UtU!#<U6R!#<U3Q!#<U%K!#<U<K!#;<1P!#<U@QO2S3LO3S3M!#<UBJO2Q!sL22p!t?5Q!#<U~!#<UitO2fQfT!#<ULO!#<U;O!#<U4p!#7$$S3N!#<X'EQ3Np+01F!#<Xg3<!#<X$O!#<X'Op+01L!#<X~O!#<X;O!#<XA!}%$P!#<X6P!#<X%J!s'$!#<XKI!#<X$tQ1ofP!v|%1up!#:~%!#9r,Q!sB9EQ1dfi!#9u+!#UR/dfh!#9u%D!#9u>Hfq!sa$p!#>f&Cp+01AfQ!#9x1Hfqf|!#9x,!tj+R!s`$!tj&A!tj1j!tj,H!tj1i!tj&E!tj?Ifr!sa$!to+Dp+01BfR!tj2Ifrf}!tj'!#;bPE!ui$!{T,B!#;h$FO4O3fQ!#;h~!#;h%yfxfwfvfrfqfh!#nV5WfVfXfU!#;h%D!#;h%P!#;h~!#;h3RO2S3QO!#;h0L!#;hXT!#;hGZ!#;h+Y!#;h3T!#;h6X!#;h4SO2S3R!#;hUV!#;h+Q!#;htY!#;h6V!#;h3U!#;h%S!#;h<S!#:O1T!#;h@UO2S3TO3S3U!#;hBRO2Q!sL22p!t?5U!#;h~!#;hixO2fUfX!#;hLS!#;h;S!#;h/2`!#;['IQ2`p+01J!#;[hD!#;[$V!#;['!#Ya$!#;[~S!#;[;S!#;[A!|t$W!#;[6W!#;[%N!s'$!#;[KM!#;[$!}E$Tp!$0X$up+01C!#9S0m!#9S+!#SC/dfl!#9S%H!#9S>Lf!s{$Kp!#=M&Gp+01EfU!#9S1!sN&A!#9V'!t5+n!tO,L!tO1m!tO&I!tO?Mfv!sa$!tT+Hp+01FfV!tO2!sN&B!tO%!#:}PI!uO$Q2b!u\$O4O3fU!#:s~!#:s%}f|f{fzfvfu!$@D'!#:{-[fZf\fY!#:s%H!#:s%T!#:s~!#:s3V!x=-!#:p$T!#:pXX!#:pG^!#:p+]!#:p3X!#:p6\!#:p4WO2S3X!#:pUZ!#:p+U!#:pt]!#:p6Z!#:p3Y!#:p%Y!#:p<Y!#9W1X!#:p@YO2S3ZO3S3[!#:pBXO2Q!sL22p!t?5Y!#:p~!#:pi|O2fYf\!#:pLW!#:p;W!#:p/3B!#:p'MQ3Bp+01N!#:phL!#:p$\!#:p'\p+01T!#:p~W!#:p;W!#:pA!|t$]!#:p6]!#:p%R!s'$!#:pKQ!#:p$EQ1dfp!#9'+N!#9'0p!#9'%L!#9'>Pfyp+01Op!#<F&Kp+01IfY!#9'1!sN&E!#9'%!t3+q!t3&M!t3?Qfz!sj$!t8+Lp+01JfZ!t32!sN&FO5!#:6RM!u1$Q3!z&$NO4O3fY!#:6~!#:6$p!$$R&!tE$@f~fzfy!#xT%m!#:G/_f^f`f]!#:?%L!sb&X!#:?~!#:?3ZO2S3^O!#:B0Z!#:BX\!#:BGb!#:B+a!#:B3\!#:B6`!#:B4[O2S3_!#:BU^!#:B+Y!#:Bta!#:B6^!#:B3]!#:B%`!#:B<`!#9%1\!#:B@]O2S3aO3S3b!#:BB_O2Q!sL22p!t?5]!#:B~!#:Bhp!$4m%]f`!#:EL[!#:E;[!#:E0J!#:E'QQ3Jp+01R!#:Eh!$Li%c!#:E'!u?$X!#:E~[!#:E;[!#:EA!|w$d!#:E6d!#:E%!}Y$V!#:EKU!#:E,s!#8v%O!#8v>Tf}p+01Sp!#;Y&Op+01Mf]!#8v1!sN&IO!~S'!sr6Uf~!sQ$!sw+Pp+01Nf^!sr2!sN&JO5!#9hPQ!tn$Q3I!t{$O4O3f]!#9h~!#9h+Fp!#bF&!#x2$f~f}!#um%q!#9s/cfbfdfa!#9k%P!se&\!#9k~!#9k3^O2S3eO!#9k0a!#9kX`!#9kGf!#9k+e!#9k3`O2S3f!#9n4d!#9n4_O2S3g!#9nUb!#9n+]!#9nte!#9n6b!#9n3a!#9n%h!#9n<h!#8U1`!#9n@aO2S3iO3S3j!#9nBgO2Q3!$cX3!t?4a!#9n~!#9nlEO2fafd!#9nL_!#9n;_!#9n0R!#9n'UQ3Rp+01V!#9nhZ!#9n$k!#9n'kp+01\!#9n~_!#9n;_!#9nA!|w$l!#9n6l!#9n%Z!s'$!#9nKY!#9n$!#8c5Wp!#H{&!$%c$p!#9_&Pf`!#8f1Xp!#IS&MO5g01fo!t|%^f]Q!$^u&p!$06/!#J$0!#]I&!#qF&u!#7I7!#]_1Q39fbOSO2S3mf\fL!$`=,^g01hNS3nf]g01ihS3of\O1O2Q3mf\!tq$j^!vK+Y!u9+W!ud1!#;V+!un$Qp!#;`&!#9G,p!uCi!#sy&Q3nf^Q3of]O1!#ud$Np!#c-/Jp!#w;/Ff\fJfFfBf>f:f6f2!$F~$g01lK!so+fVO3g01mo!s8,UO3!$c&+O{g01oTS3p!#6\$+01UO1g0218S3qg022_S3r!sB/!#4B$SQ3QO3O2g024BS3sg025mS3tg027KS3up!w$'V!uA%!w/%O3g0293g02:OS3vQ1o!w~+aQ3nf`Q3of_O1O2S3w!yU0!#{n+!wGoQ39feOS!%<2$2;iS3x!t\+w!tE;@f~!s~8bg02=ES3yf0!#jW%TO1fb!#5w+F!t6&>gS3zf1g02@MS3{Q3sQ13g02@jS3|f!#_f$O2!vJ$BMS3}!s9-feQ1dQ1i!#3G&d!sm$D;S3~Q24g02E[S40!sx%Q3|f!#R/'41O3Q1KQ1MQ1LQ1bO1S42O2S43O2!#EA%g02F8S44g02GSS45Q1of0f2Q!tp'Q41O3S46O5g02HmS47!sH'!ud%VO1Q3rQ46O1!#XL$!#95$i2J1v!s1$JOHO3i2K1LpB212Ki2L2x0!s2$LfG!#>&Up+01Ufdp!z&,!$@M$!#A01!%=y$nQ1ofg!#g1&Q1Z!z{$JHS48Q45g02KlS49!sC&!tN$sp+01YO1O1!s7&w!s73p!s73h!s73b!s7+O6S4:g02MOS4;Q!|b-!sD$S4<!},$O1S4=Q!s3&PYS4>!s3$f1f0O7O4i2M4res!vn%MO2i2N2p3!s4$NO2!x3%R=S4?Q!x-%eQ!uI%[!uI/W!uI3W!uI3W!uI3W!uI3!s7$O6!u;+WO1O5!w]'!s;/!%9B+6p!#|^$FO3!#Bs'g02SWS4@!sY+XO1!uq$U<S4AO3O1!#AN&!#K:NX!t8%3T!v}%4O3fd!#K:~!#K:+!$A=%!#7X/!#3E$!#4E7jfifkfh!#K@%W!sk&c!#K@~!#K@3eO2S4BO!#K@/!sC+dO2S4C!#KMXg!#KMGm!#KM+l!#KM3gO2S4D!#KM4k!#KM4fO2S4E!#KMUi!#KM+d!#KMtl!#KM6i!#KM3h!#KM$4F!#KM;4F!#J41g!#KM@hO2S4GO3S4H!#KMA4EO2Q!sL22p!t?5h!#KM~!#KMlLO2fhfk!#KMLf!#KM;!yj$I!#KP-^!#KP'\Q3^p+01]!#KPhff0O2S4J!#KP&4Jp+01c!#KP~f!#KP;f!#KPA!v6$K!#KP54K!#KP%a!s'$!#KPK`!#KP$!#=N<i!~W&_Q1ZO2Q48Q45!#:y%_!#:y-[!#:y2[!#:y2[!#:y2[!#:y2!s7$O6Q!#=<0!s<$S4LO1Q4=Q!s-%>!s-$!#=2&!#=&&!#<|,Q!#<w'gQ4:p!#>0-!#;s3Y!#;s+!u~=j!#ln'!u~4`!u~/\!u~3\!u~3\!u~3\!u~3\!u~8!s<$S4M!u~&M!u~&M!u~Jh!t|&^!t|/Z!t|3Z!t|3Z!t|3Z!t|3!s7$!#?w,Z!w&7!sK%!#?u,Z!#?u0Q!#?p,!v-%!#?k\\!t-%3Zp+01]O4O3fh!#?k~!#?k+!#Qc+!#zM+Jp!$3\&!#M=6nfmfofl!#?n%[!sn&g!#?n~!#?n3iO2S4NO!#?n/4G!#?aXk!#?aF21!#?a'20!#?a3kO2S4O!#?a4o!#?a4jO2S4P!#?aUm!#?a+h!#?as!uJ$!#?a3m!#?a3l!#?a%Q!#?a<Q!#>H1k!#?a@lO2S4RO3S4S!#?aBPO2Q!sL22p!t?5l!#?a~!#?alPO2flfo!#?aLj!#?a;jO!#d0/e!#?^'`Q3ep+01a!#?^g4!%UH$4T!#?^'T!~X$!#?^~j!#?^;j!#?^A!|w$U!#?^6U!#?^%!v9$e!#?^KdO:!y`%f0!#<a;l!~W&b!#<a4b!#:c-^!#:c2^!#:c2^!#:c2^!#:c2!s7$O6S4V!#<d1!s?$S4W!#<d%W!#<d%W!#<dIk!u#&a!u#/]!u#3]!u#3]!u#3]!u#3]!#<d1]!#<d6]!#<d&!t`-lQ4V!uT0!s\4!v;&!#4U&^!#=@<`!#=@a`!t-%3!#F3%4O3fl!#=@~!#=@+!#h96!$6f+!#ckBrfqfsfp!#=L%_!sz&k!#=L~!#=L3mO2S4XO!#=L0R!#=LXo!#=LG5!#=L+4!#=L3oO2S4Y!#=L323!#=L4nO2S4Z!#=LT21!#=L+l!#=Lt4!#=L521!#=L220!#=L%[!#=L<[!#<31o!#=L?20O2S4\O3S4]!#=LBZO2Q!sL22p!t?420!#=L~!#=LlTO2fpfs!#=LLn!#=L;nO!$qA7bO2S4!#V9+dQ4^p+01e!#=YhG!#=Y$_!#=Y'_!~e$!#=Y~n!#=Y;n!#=YA!}+$`O2S4a!#=\4`!#=\%i!s'$!#=\Kh!#=\,!#9W'n!#;9%d!#;9-`!#;92`!#;92`!#;92`!#;92`!#;91`!#:[6a!s\$3h!#:N7c!#:N5JQ2;!vI$!yG$aO2S4bQ2;!wA'Cf0O1Q!%yR%!yj'!|g%0122g02VdS4c!sR%Q4bO1O2!sR%g02W>S4d!yS%!sG$4f0Q!&75%9Q1b!#?A$eO1!v{&JS4f!tS%4S4gO2g02WZ!sb&!s@+O6!ti%g02X9S4h!sC$gO2Q3iO3S4ieQ4ig02Y!#={+d!#44$bQ3if2g02[BS4j!|Q'CQ4aO1S4k!uZ$EO1O2S4lQ2FO!%|K%Q4kQ1CO2!s9$S4mg02[iS4n!uM'BQ13f!~K%0!s4%!tk%\NQ1Bf1f0O2O1!sE$B!sK%S4oQ4lQ1V!s_/4kO1S4p!sr0CO1S4q!u}$\lS4r!vg,!s%,!sk0!s1:V!va'c!th%]R!ts+^5Q1V!ts&!#9n&H!xH%S4sQ4kQ4p!s^%Q4p!#7b&!s=%O3e!vQ'Q4qg02^Y!yM$!x[+CQ2C!ta:2;!s{&!yu%!tG&0Q2EQ1C!sA&1CO2S4tO<S4uOBQ2FQ2F!s\'!wP$vO<f^O4Q4mQ4jQ28!~Q&2<!#6,'oO2O2S4w!&&e2S4xQ!&&c+!xr$wO1S4yQ2C!sR21S4zO2S4{!uF$>!sd%|Q4n!ub&28!u\$Bg02_>S4}Q4xQ4{Q4r!|d$;!v0/g02_`S4~!v8&2CQ1Vg02`@S50Q4wQ4y!w0'y!&+h2Q4z!sB'zO2S51OBQ2>!ta'!vj+!to'52O<faO4Q4|!v9%g02`cS53!v#3Q1BQ2CQ5!t1%O2S54!uQ5Q4}Q53!sN,!t;'5!vj%55!tz551O<p,2FKO4S56Q54g02bFS57!v|458!wK$C!tM&9Q57!uJ%!s<%!uJ-:!sA$!xN0s!xN$5;!sU/5;!uO$57!t|%!s>,!t|&<!sm&!#8h,u!sm%=!sU0=O1!}0$bkS5>!#=I+[O2S5?Q!#B{$!sS$5?!s1+25O2S5@!s4'4!s],]O2S5A!sG$O2!#?y-g02c\S5BQ1MQ1RO2S5C!&77$Q1MO2S5D!ss&1RO2!s?'S!si'S5!%I0%S5F!sN'!s\$GQ2Wg02dDS5H!t$%f!#7X$000i2O2Ha!}#$OS5IQ!sS$!sd'SO2S5J!to+!sI$Kf1Q4cg02dhS5Lg02eN!t8'O2Q5DeS5MO1S5NQ5!~|$1Ug02eoS5OO1Q10Q5OO1g02f[S5PQ13f!wM$Qg02g9S5RQ13!sE$gWS5Sg02h;S5T!s;'hfS5Ug02iES5VQ5Vg02ieS5Wg02jES5XQ!sQ&Q5UQ!sG$Q!sB%iS5Y!sB:kMS5Z!}D%l8S5[!#3q'5\g02l[S5]g02mBS5^!sA$:O2S5_O4g02meS5`O7S5aQ!t,9Q!t$$Q5_Q!sk$nES5b!s7$!t4%!wa$cQ18Q1QO1O3S5dO4Q!sy%eO7g02nhS5fQ5VO1Q!uS9!tGB\g02oJS5gQ5_!t%+hQ5eO7O8g0301!sd,WO2S5ig030Sf0f2!~6$6Q1F!#84%6g031Ef!#b}$1FO3dg032!&>w$Cf1O3O4S5ji2P4__ffpB212Pi2Q8__varmap!s8$Qi2R5__wit!s5$Ri2S4__x!#;U$!#E+$AQ1|Q1Hf0!z;&k!#D#%B!t5%2S5lQ1Hf1!sE&m!|M-12Sf0Q4Zp!#yk$i2T7__arith!t<$Ti2U7__sat13!s7$Ui2V!s7&2!s7$V!s='W!s=&4!s7$Wi2X5cstr!s]%Xi2Y!s5$!s[%Yi2Z!s5$1!s5$Zi2[!s5$!$2m$[i2\4cstr!s4$\i2]3FK!sA%]i2^5HFRM!s5%^i2_4HLV!s4%_p!#m&$HQ4h!#BF+!uk$eO6g032PS5ng0343S5o!#Z?-dO1!#@n+O3O1Q2J!vx$!#Iz&cO2S5p!y6$k!w?$Ip+01[!t7%Q!#B~'!#B?$cO4S5qO2f1O6!t\+g035VS5rg0374S5sQ5qQ4^g038QS5t!t[/e!#7{$uO1O!#9W%SO2e!so+Q5rQ5oQ5u!t9$Q4^!sL-S5veQ5vQ!#By-!#7N0pO2O2O1S5wQ!#C2+5x!#C2-5w!#C2,5yQ!#C,<4oQ5x!#Av15wO1S5zQ4qO2Q!#BN^4sQ5wQ5!#=K&5z!#Aq'!s=$!#Aq0Q!#@n-vO<f`O4Q5y!#@c:q!#:L${!#@c35|!#@c15{O1S5}!#<I%~!#<;,60!#=}9|Q5~!#@K7Q!#@F0Q50Q5{Q5}!uX'}!#@A6!#@6252O<fcO4Q60Q56Q54Q58Q!#>2,!#=z6!#=3$61!#=3-61!#=z/!#=j6w!s]%2!s]02!s]%>Q!#<y%!#=X&AO2Q!#=M7_O2!#=J5Q5CQ5FQ5IQ5KQ5NQ5Ep-0!vE$UQ!#;;-Q5QQ!#;#%Q5S!#7^8!#:a93:8!s?7f3O6S63Q5eO7Q!#8x'eO8Q5iQ5j!#7+$!#6x$!#6o$!#6g$i2`4__p!#6u$`!t{'Af1Q5kO2Q5m!#6Q-!s+$`f!&O~%Q4\O2Q4\p+01jO!#5g$T!#65$!#6A-!#66$!#6,$!#5|$!#5s$!#5j$!#5b$!#5[$!#5R$!#5J$Q1Hg03:\S64Q5s!#492dO4Q5pQ!#3g0fO1O1S65!#3g$!#3e+64Q5oQ65!s_$Q5p!sD+S66eQ66p,5DPATH!so+gO1Q!#6G0g!#6G&eQ4CO3S67p+01hf5f2p+01`!#`3$g03<>S68Q5rQ67!$3f&3|Q!$KN,gO1g03=gS69!sJ$O2S6:!sO$O2Q6:O4p,5DCORE!sX+h!t\4h!t\'fQ4BO3S6;p+01if6!$G@$af2f1O8Q1A!#UW%!$Fk+!tZ1hO1Q69Q6;O!$NY%iO2S6<O3S6=O!#e3&!{`$g03?PS6>Q3rQ6=O1S6?O1S6@!|6%6@!#7i+!ss%S6!%m@+!#D#$VQ6@g03A6S6BQ6?!||$6A!#ZN+3!#7},3g03B]S6C!sO&!vQ$DCS6D!s7$S6EO2Q64!t:%!#^2'CQ!s>$!s4$g03EkQ1SO1S6FQ!$JZ'!uR%G!#GU$6G!xs$!s$/!vQEi!vQ%!wV1i!wV'gQ4EO3S6H!vo'jO2S6IO3S6J!vo1Q!vj&JO1S6KO1S6L!vj&L!vj-!sn$S6M!vj5LQ6BQ6K!ve%M!ve:Q6C!sJ&O1Q6D!s2$S6N!v[&H!v[2N!#B<'!vQ0!u4$O!vQ&O!vQ2!#o9Pj!{w%4Dp+01kO4O3!&P%$!#o9~!#o9$_p+01!$:x$p!$/+&!$Xo+!#oC+!$Fc1Ip!$WB0p+01Ef|f{f}fz!#oH%i!t1%25!#oH~!#oH227O2S6PO!#oH/!sC+6O2S6QO!#oUV29!#oUG?!#oU+>!#oU229O2S6R!#oU4=!#oU328O2S6S!#oUU;!#oU'26!#oUt>!#oU6;!#oU3:!#oU$6T!#oU;6TQ!#n<09!#oU@:O2S6UO3S6V!sw4!#oU06SO2Q!sL22p!t?5:!#oU~!#oUl^O2fzf}!#oULx!#oU;xO!#oU-4!$k,+nQ4Rp+01oO!&5on22O2S6Wf0O2S6X!#oU&6Xp+025!#oU~x!#oU;x!#oUAxO2S6Y!$-056Y!#oR$2!uO$3!#oRKrO:f0!#<$Ak!#<$6k!#<$&iQ4!|k$!#;}$lO!~-$Q!#;w4!t':l!t'7l!t''jQ4NO3S6Z!t-'mO2S6[O3O1S6\O1S6]!#<k%]!#<k,!sT$S6!%5J+!#<k']Q6BQ6!$kF$6^!#<k>\!#<k,!t7$_!#<k%Z!#<k1_!#<k8[O3S6`!#<k%`!#<k2!v=Lm!v=7m!v='kQ4PO3S6a!v='nO2S6b!v=%cO1S6d!v=&d!v=-!sT$S6e!v=5d!v=$c!v=%e!v=?c!v=-!t7$f!v=&a!v=2f!v=9bO3S6g!v=&g!v=0!#@$Pn!yF$Q4O!~~%4O3fz!#@$~!#@$+cp+01bp!$Pl&`p!#@,&[p!$q]4!$Fx+!#@<;!$0^$p!&#S$!#@1%m!#@1%9!#@1~!#@13;O2S6hO!#@1/6UO!#?|W=!#?|GC!#?|+B!#?|3=O2S6!&NJ42A!#?|4<O2S6j!#?|U?!#?|+:!#?|tB!#?|6?!#?|3>!#?|%k!#?|<k!#>c1=!#?|@>O2S6lO3S6m!#?|BjO2Q!sL22p!t?5>!#?|~!#?|lbO2!%8/$B!#@#L|!#@#;|O!#@#/\!#@#&2!#Y;%23!#@#g6Q!#?r$n!#?r'np+029!#?r~|!#?r;|!#?rA|O2S6o!#?r6o!#?r%!|h$7!#?rKv!$_\&!#;^Eo!#;^6o!#;^&mQ4RO3S6p!#;^%20!#?}$O1S6q!#;X%q!#;X,!sN$O!#;U3!tO>20!tO620!tO'nQ4XO3S6r!tO'1O2S6s!#=/$tO1Q6BQ6tO1O2!tT-!sS$!#<c>t!#<c,tO1S6u!#<c%r!#<c1u!#<c8sO3S6v!#<c%v!#<c0!uoL1!uo71!uo'oQ4ZO3S6w!uo'2O2S6x!uo%y!uo&y!uo2w!uoCy!uo-yO1S6z!uo&w!uo2z!uo9xO3S6{!uo&{!uo-!#?RO2!ya%Q4Y!~Q%4O3f~!#?R~!#?R+gp+01fp!$P`&dp!#?W&_p!%2EH!#?f1!%+l+!&'2$!#?U$21!#?U%=!#?U~!#?U3?O2S6|O!#?U0l!#?UXA!#?UGG!#?U+F!#?U3AO2S6}!#?U4E!#?U4@O2S6~!#?UUC!#?U+>!#?UtF!#?U6C!#?U3B!#?U$70!#?U;70!#><1A!#?U@BO2S71O3S72!#?UB~O2Q!sL22p!t?5B!#?U~!#?Ulf!#N=$C!|`$!#?XKp!%X+$!#?[8!sC&!#>`,!w,+4O2S73!#?k'6Q7!s=$7!#?khUf0O2S74!#?k&74p+02=!#?k}!u~1!#?n1!sC0!#?q8!sI&S75!#?t575!#?t%;!s'$!#?tKz!%Wl'!#;ZD3!#;Z63!#;Z%21Q4\O3S76!#;Z&4!#?t$S77!#;W$77!#;W0!sP%!#;W=!tX=4!tX74!tX'2!yZ,!t/$S78!tb'5O2S79!te%:!#<]+7:O1S7;!#<]$!sT$!#<],!s>$!#<]479O3S7<!#<]$7<!#<]-!uGU5!uG75!uG'3Q6WO3S7=!u='6O2S7>!u=%?!u=-?O1S7@!u=&=!u=2@!u=9>O3S7A!u=&A!u=+!#>rP6!wG$!w>,3!tv%7O4O3!#<i%!#?#~!#?#&kp!#q|&ip+01hp!#?+&cp!%JZW!#pn+!&-r$!#?#%5!#?#%A!#?#~!#?#3CO2S7!%8A171!#?#XE!#?#GK!#?#+J!#?#3EO2S7C!#?#4I!#?#4DO2S7D!#?#UG!#?#+B!#?#tJ!#?#6G!#?#3F!#?#%E!#?#<E!#=f1E!#?#@FO2S7!sz$G!#?#A7DO2Q!sL22p!t?5F!#?#~!#?#lj!#?#$G!|`$!#?#OE!#?#>E!#?#/6S!#>r':Q6Sp+02;!#>rhl!#>r$H!#>r'Hp+02A!#>r~!uq0!#>r5E!#>rD!}_$I!#>r6I!#>r%?!s'$!#>rK~!#>r0!#;$H7!#;$67!#;$&5Q73O3S7J!#;$&8!#>{&!$+M,!s2%Q64Q!sN$!#Rp-D!tH>8!tH78!tH'6!}M,5!#Y5%!tO$9O2S7L!#YE$!#<#8LO3S7M!#<#%M!#<#+!tdI9!td79!td'7Q6Q!tZ,:O2S7N!tZ?NO3S7!$/'%7!$/'&!#=YP:!v5$Q6Pp!|?$!#=O%G!#=O~!#=O+op!#oK&mp+01lp!#=T&gp!$/?4[p!#=cC!#n=+Np+01K!#=O%9!#=O%E!#=O~!#=O3GO2S7!$/217F!#=OXI!#=OGO!#=O+N!#=O3IO2S7Q!#=O4M!#=O4HO2S7!&U&U2K!#=O+F!#=OtN!#=O6K!#=O3J!#=O%!&U&<7!&Si12I!#=O@JO2S7TO3S7!&U&B7RO2Q7!&U&3!t?4J!#=O~!#=Oln!#=O$K!|`$!#=OOI!#=O>I!#=O0j!#=O'>Q6jp+02?!#=Og71!#=O$!&U9'7!#^%$!#=O~!uq0!#=O5I!#=OD!}_$!&UB67!&UB%2C!s'$!#=OJp+01C!#=R$!#:>D;!#:>6;!#:>&9Q6S!#:>+<!#<#%!#:;8!s~1<!s~7<!s~':Q6R!s~,=!#Tl$X!#:v%X!#:v%p,4DLSF!sd+=!$J_22=!sv';Q6UO3S7Y!yk$fKfHp+026fGfFO8!#30$g03FHS7Z!v#;=!u#%7YO1O2S7[!sp$!ug%Q7ZQ7[!}r$,5DLIV!$LC'!$U%$!tb0>!tb'<Q6hO3p+02?fLfIp+027fHfGO8!$zV6!s^%!$zV%!#5G/@!#5G&!s\-!u;;@!w<7@!t`'>Q6iO3S7\!w?'A!uV&!${t-!s+&,4DFIN!sj+?!u^4?!s|'=Q6jO3S7]!t:$fMfJp+028fIfH!wB&!u$??!w=&!%vU&2@!tb-Q1D!vJ8@!vJ-S7^!#6j,Q5rQ7\O1!#8-4!#^2@A!vW7A!uY'?Q6lO3S7_!ts'BO2S7`!{s%!#^$,!sF$!#800p,3DRC!wg07\!t'$fNfKp+029fJfIO8Q1DQ!uA&!xe$A!xe%!+6?'3!#D5,`O3S7aQ2kO3S7b!sH,7aQ2mO3S7c!s7-!$>e%!xF,ALL!un07_!uI$fOfLp+02:fKfJ!t^&bQ7c!}L%!#ItHB!ve7B!ve'@Q6|O3S7d!ve'CO2S7e!#3Z&O1Q64Q!sD%!wzGC!t;7C!t;'AQ6~O3S7f!t;'D!#4l&S7g!wz-f!wz74DBUF!uL07d!t+$fPfMp+02;fLfK!{E,!w`+eO3!w8$!zu8C!~A/!$\i$!$Zr$!u6-D!u6'BQ6}O3S7h!v,+!{H,!sY1E!sY'CQ!#nm$i!{f/!uO0!#@/$38!tg$!$j:52AO4O2!s8$!#LL'!wI?D!}t&h!w''E!#O6&jO1S7kO2Q1BQ7kf0!#:Q'IfCQ6}fOO6!t2,7g!sO&gQ6}!#;J$!tq=B!tq+!v~$!#iDBE!tq&i!tq'F!#9d$lO1S7mO!#i%$mO1O2f0!%1h%If@Q71fP!%0U&Q1VQ7k!sO$j!wT$71O3!tq?C!tq1!#5T<F!{%7F!x>'DQ7B!#;l+GO2S7n!#5rCG!y{0!yM,!tq2EO4!#5zRH!t{7H!t{'FQ7C!t{,I!xv'oO1S7pf!|p3!w,%5Q7BfQ!w,+4@Q7l!uUBF!uUIDO4S7q!uXSG!uX7!vo$S7r!vT$Q7D!u[,HO2S7!$/,$7tO1!uw$!|w<7q!y%&!#7u4sO3S7uQ2kO!yH'7uQ2m!u+%!#6y07o!#6$%7C!uIII!uI7I!w{'GQ7F!uF,J!#5x&!wu:4Q7DfRO6!u:7nO3S7v!u:0v!u:;!$1p&7D!u:+7p!tX$!v\1!w_13qQ!wK02Q3sg03Gk!xj3FO4f0!u]$Q7F!v<5!sB&!~d%w!xK%xfPfT!vm'BQ3rf0!y~$7FO3e!$wU<p!'%F$O2O1S7y!sE$!$wX$7z!$wX-7y!$wX,7{!$wX@7zQ!$w$07yO1S7|!$wXg7yQ7|!$t~%7|!wD,yQ7|!$wX@!#Js$4S7}Q7{!$w^9p!%H~$O2S7~!$wa380!$wa17~O1S8!%6S%82Q2!$wa'83!$wa880Q82!$waJ7~Q8!%70&81!$waJp!'3m$S84Q83!$wgJp!&7g%2S85O1S86!#:u%2CQ85!uH%7!$wp5!#B&5!#YL$PO2S88O3S89O1S8:!si%;O1S8<!t%-!$n`$8=!$xh3p!%7'$O2S8>O1S8?!s[-!w$&@Q!%7X,2@O2S8!$x~$S8B!sT&8!$y%:2BO2S8C!$y+5S8D!$y/4!wk'!$y/0g03ISS8!sD$!%5J$!t~$Ff1g03J1S8G!#7`$4S8H!$yXXQ5h!%42DgQ!%4r%!+O|%2S8I!%2t&8JO7S8K!$y{'8K!$y{Da4__x!#@w$a!uo'!#aa'f1!#X3$AQ5l!%Fw$2!v`0!$z8&a!#b4-TO2S8L!#4u5>p+02W!#<V%8MO1S8NfB!$z^Bi2b5cstr!%1}$b!s+$!$zmN!~^%!|,@86Q!{V18<Q8=Q8?Q8@Q8BQ!y;?3Q1XQ5Og03JOS8Og03K;S8P!$vJ$KdS8Q!s1%LMS8R!s1&n!x%+Sg03MLS8T!s@%N5S8U!#79&8VO3Q!s@$Q2EO2S8WO!sJ$TS8XO2!z]'O3!z_'Q!zZ%8Ff1!z_&3O2S8YO4!zMD!z3>g03O@S8!z>%!z8%N!u5+[Q5_!tc$OcS8\Q!zH+!%%=+!{5B8\g03PJS8]!u1$IQ8[O3!sk&!zzC!zr%i2c4__x!#G-$cS8^!w_-!wk%Vf2f0O2f1!#>#&f1Q21f2f3!#M]/!{2+!s+$cS8_f0Q8NQ8LQ6BQ8MO1fAO!zC%!%&J@!zaTf:O:!#Jy$g03PmS8`f0Q3}!#>5'S8aO2Q1VQ1Vg03RRS8b!#a}$Q1L!+cn,8cg03RoS8d!%N=$!%TC&N!s%:QO1!s$1S8!%88$8f!sc&NQ8eO1S8gO1S8hO2S8i!#m6$2?Q!t<$TOS8jf0Q7F!ty%3S8k!#`{$Q1BQ3zf0Q7wQ8aO!#w6$1Q1VQ7xQ8iO2Q!u;+8cQ8dQ7w!u&$!tJ$8!$]S$!sB%21Q8kQ8jQ7wQ21Q7FQ7x!#I%&3O!#b<'!#NZ%8`f1Q!&Kj%2JO2S8l!vZ'!t@2f1!t?1S8mQ7P!tE+8jf1Q7P!sm%3S8n!uN01!#5//!t;'O3S8oQ8l!ue/!#5]$8o!vx%pQ8m!ur5!sD$!ur;nQ8jQ8o!ur$PQ8p!#Fx&!ur+!#vLPJp+02H!uP&K!#vL&W!#vL~!#vL'!#}f$>p+02=p+02<p+028p!$Vi%!#ve2!$5J6!$M_1!#vy+^p!&,@$!#Gm%!t=%U!#vL~!#vL3WO2S8qO!#vL/!sC+V!s>+!#vVQY!#vVG_!#vV+^!#vV3Y!&}I52]!#vS4XO2S8r!#vSU[!#vS+V!#vSt^!#vS6[!#vS3!&6:$S8s!#vS;8s!#T-,!v7$!#vS@Z!~0%t!st4!#vP08rO2Q!sL22p!t<5Z!#vP~!#vPk2>!#vP$[!|d$!#vPOYO!#vP=YO!$Lz7LO2S8u!#v]'NQ8up+02OO!$~hoR!+5Y%8v!#vg&8vp+02U!#vg~!v00!#vg5!sC+!#vg<YO2S8w!#vg58w!#vg%S!s'$!#vgNS!#vg&8`f3Q3}f!wN'!#;n:3!#:;0Q7Q!#;k-3Q7Q!sg%!#:/%!#;h%4!#;h/4p+02M!|^%xQ3}!s7-!#;q3x!#;q$y!tV34!#;k3!#<52x!#<5=jf4Q7T!tD%3Q8jQ8xQ21Q7TQ8y!#<A$M!#<A,!#^F$8d!#Zq-M!#Zq$!#]+,M!#]+&KQ7TO3S8zO2!zW$!uz&6!uz06!{?%!uz${Q3}!s70|!u}4{!u}%}!u\/f0!uxB{!#@b2~!u{26!|o,!u{${!s>$uQ8!'wz$2OO3S90!y`0If0Q8d!uk1S91g03Um!v;0!uu$6!ur&5!ur05p+02N!ua$92Q3}!s7-!uo392!t/%3!uS09!xjB!s\$!xj=5!~j,KO2S9!z=$N!uz%92Q21Q94Q9!$OC%N!xw5j!xw/N!xw4N!xw'LQ94O3S95O2!w/-!y#+7Q89Q3}!#Y''!ut28:O1S96!uR2!t4+OO1!{iD9!u}<f0!x_$9!#5o/MO2Q96!um%P!um,!xf,j!ul0!uI+S97g03WW!sD095!sG+4!xv%!{=/!{01!uN/N!uN7!zw097Q!zS,Q88Q11!yr%O2S98Q4cQ98!|&$1EQ98Q3|!#>x$Q!#p1$!sT+!sE,:p+02S!sE&!&rX/!#;=$3np+01]Q3op!&N:%2S99Q!&ra,!$-a$Bp+0!#:X$@p!#F^9;p!$?j&9p!#Fm-!$VY$!{n$!zL$!wV$!wO$!y`$0p!$>|9!#G=E!$Up$Q3!&>T$!&sW$Q!&sR%p!uV$9!%'=$p!u95!u&,!tZU_Q3yQ3tQ3!xt$Wp!w&%p+02Vp!#<\$!&qR$2P!|<$1_Q8CO4Q3zf;!#34'f1O3Q3}f!tQ$TO2!#Kf$bQ1!&sn1Q3~Q24!#l>'f3O3Q!&sD,Q44!&'@%0!t`,Y!tT%!t`$X!tq$O3S9:!tJ,3O3S9;O5Q!&sS%Q9:!u$&R!&sT$9;!&sT0!s+$JOHO3Q68!#lE2RO!xG$Uf2f<O4!%<T&9;!#Ja%!#zK5f4!#~/%9!,8U%9<Q8!#=1%!#Ws%!sX35O3O1S9=!#xf$9=!#UP$!~>'UO2S9>O!#yq,!$%M9f6!sn%!$_[,!s2%Q!se%!$6V5f7!t{%O!$5r5f8O3S9@O2Q1HQ9@!$I-&1EQ16Q!$4A,f9O3O1Q7ZfC!x#$!#v?6!&XH-!#Iz/^!$3->f<!sA$!$2G4!sQ6;!sQ+!#wk:^!tR-S9A!#IP,!xc3\!#zEEf=!vX%!wn,]O2S9B!#sU11DQ!t9&!sJ$_!$0-;f=O3S9C!$0,$9D!sG,9C!$0,$9E!s7-!$0,/!t3$DQ9EO!$/[>f>!xY'O1Q9B!uM;?O3S9F!{#%G!uS,_O2S9H!uS3!u81>!$,]>a!wD0I!$,`%9HO2!wO>a!wO/!tI/!tO'BQ3zfIQ9FQ3}!$:L$b!#=$09G!#:P:a!#<xD!u~$!#?w;!sp/Q9H!tK%!#?t$FQ21Q9HQ9G!#4W$b!#[0T!#;6'2Mf@Q1Y!#MZ&Y!#MU/Y!#X4',3s!t\%df1O2!xD%f!#aI$9JO4g03YAS9K!y-+!sB%O2S9LO4f0O4i2d2x!+ti&0!#M7&d12=!#7e$o!#\M~!#\M+Wp!#9a'p+02Tp+02Pp+02Op+02Fp+02Ep+02Dp!#=VH!#=3+6p!&I+$0p+02a!t=&m!#\M~!#\M3oO2S9!%b/+!#\M0nO2S9NO!#\PV31!#\PF37!#\P'36!#\P23!xz$!&b|435!#\S330O2S9!&b|U33!#\S+n!#\Ss!uJ$!#\S233!#\S23!,,k%9!&b|<9!&ac131!#\S?32O2S9RO3S9!&b|B9PO2Q9!&b|3!t?42!#\V~!#\Vl!'<8$!#Fu$6!#\VN21!#\V=21O!#\V7dO2S9T!#\V'fQ9!sT$g!#\Vpj!#\V%9U!#\V&9Up+0!$2t$!#\V|21!#\V=!sC,!#\V;2!}v$V!#\V59V!#\V%k!s'$!#\VNkO:i2e3CR2pB112ei2f4XBUF!s4$fi2g4XALL!s4$gi2h3XRC!s3$hi2i4XFIN!s4$ii2j5XLIVE!s5$ji2k3LS!sk%ki2l3RC1!s3$li2m3AO!s3%mi2n3OL!s3%ni2o3NA!s3%oi2p3NI!s3%pi2q3D!s3&qi2r2DP!s2$ri2s3ENT!s3$si2t5Ecore!s5$tf!#P\3=!{6&Q1Y!#@]%1f0O4!#Pi6a!#Pi%`!#Pi%!'DL$9WQ!#Pi-!#:HT!#Px~!#Px5!#Pi%e!#Pi4aQ9Wp!u9:!u&,!tZUb!#Pi/Zp!#3G+Yp+02X!#Pi'S!#Pi$!'E~+!{9$4Q3zf>!#]%+!wo+!,Ql$3Q3}!$,u,!uR$!#Q$B!sj,4f3O4S9X!#Q8E\!t{%!u/$[!u@$O3S9Y!tg,9XO3S9Z!#Q9-Y!uP&U!#Q9%Z!#Q9MU!#Q9$X!t{,3f2O4f?!#QF,Z!#QF<!s],5f4O!#QS'[O!#QS$[Q!#uF&EQ!#QS6!se,6f5!se%S9\!#Q`%!%e\$8r!#QSE!sn,7f6!sn']!#Q`,]!sr-!$a86!sf+8f7!u='O!$`a6!sO+9f8O4O3S9^!#M/$9^!#Qz;!s[,:f9!t+%Q7ZfF!#R/;_!#R/:a!$^7?!t5+=f<!t5&!#R<F!s^,<f;!s^-Q1DQ9I!#>z,!yR3_!$MGF!t'+>f=O4S9_!#R82`O2S9`!#R85I!un,b!$[@<9_O3S9!$[@%9!$[@,9!$[@%9c!s7-!#R94bQ9!$ZnA!u8+?f>O4S9d!#RI-`!unD@f?!y?%!$/b$9f!uq,bO2S9g!#RV?Q9d!#RW>dO!$Y639gO!#RT>d!#RTGLQ9eQ3}!$^=$e!#RT1f!#RT:d!#RTEe!#RTGdO1Q9g!tK%!#RT$eQ21Q9gQ9!%Gq$2e!#RT+g03YY!#RP&!#RB+!#R4LefA!#R4'A!u:$4Q!#R+-!s:%2O4f@O4S9hp+022!#Qh~!#Qh+Zp!#:`'p!#da'p+02Rp+0!#>K$Hp+02Gp!#>UH!#>2+9p!#G~$0p+02d!t=%30!to%S9i!#Qk~0Q9RO!#Q^/9OO!#QQW4!#QQG:!#QQ+9!#QQ34!$-{538!#QN43O2S9!%mQU36!#QN'31!#QNt9!#QN66!#QN35!#QN%!%mQ<9!%l8134!#QN@5O2S9lO3S9!%mQB9jO2Q9!%mQ3!t?45!#QN~!#QNPS9n!#QQ>Y!#42$6!|V$!#QQ'S9o!#QTF4!#{+$pQ!#QW94O!#QW7gO2S9q!#QW'iQ9qp+02j!#5^$S9r!#QZjm!#QZ&s!#QZ's!~z$!#QZ~!v6'Q!#QZ94!#QZD4O2S9t!#QZ6t!#QZ%n!s'$!#QZ&S9uO!#Q]AS9vp+01n!#L/,20!#N_%o!#N_%n!#N_$wp!#b4/!#7J+Np+0!#7r$!#NjT1!#LC/ip!#<{$p+02hp!#WC$!#Iq%b!$#D$!za-T!#LC&MfAQ3}!$qZ$f!#L'%24!#L'9fB!#KhCk!tH%!tT$j!te$O3S9xfC!#KY-x!tf&dO1Q3rfC!#KX8S9yg03[>!#Ra020Q9!'os/!vu8Qp!#f:/!w+,Lp+02Kp!$E`&!#;iT!#S@U!#RM$24!#RM%1EQ!#QK$nO2Q9yQ9yf>Q1l!s>,o!$#=$8!s5%20Q1l!uw/3!yy%22!yy%2!#jj%z!v30!#>N+!#iG1!vB~!vBP!v3&7O!$%}$5i2u2c!#6^$up+01Cf1f0O6i2v1E!s<$!'lT$uQ1l!|~/1!v'&0!|~&oO1!#~q-p!um0!u^,!u6U2!|{0!{A$!#EB%!}/$h!|{+c!|{%2!|{,U!|{'NfBQ3}f!tP$g!|{'5!|{;C!|{D!y5$h!tT%!}/$jO3S9{fD!|{/{!tf&e!|{%D!|{7f0OIS9|f0i2w1!&}B$wi2x2c!,cQ$xO8Q1lQ9|!#FIG9z!zE$!'Df&2V!uT$iQ1Ag03\_S9}p!#We'p!#F>/!wp,!z7Qf1f0f2OC!t1%^:S9!&#k%3!wK,ZO2S:0p!}P':f0O6!sV%_ZS:1!#8y-6O2!#=$-6O2Q:0!xm0!}-$k!w?%!z=$mO3S:!'xI%2h!xp%7Q:0!#Y6$!t;'!xO2F!xO;:2fG!x1-!t#/Q3rfG!x1'!#:?,?!s-&JO2i2y2ms!s4$yf2O5g03a<S:3!#3G+f0Q3zfPfDQ3}f!~`$iO2O3!''4'E!x?$S!#3f+Q3of!$;$$!#L:~!#L:~!#L:,9iQ9n!#OgNjfF!#Og'F!#Og5F!#Og'E!x^%7f0ORQ!#Cv,3!#Cv$!#C\-9r!#B?09q!t0&E!#{c%:!%pQ$!tU,ifEO2Q:!t0$!#C^%!#Ah$!#@82O2f0!wb;!#6+$4!xI&3!xB%!}d9Q!}_%]p!#bW&!}i,!#6[+!#8zP!}_-Q!}Z6\O2S:5p!wy'<!|E'!}U18O2S:6!}X/!s8$7Q:5!}[/!#C[$m!}[$3!xi$oO3S:8!|Z&j!}[%9Q:5!w{%<!}[9H!}[<8fI!}[/!t#-Q3rfI!}[A!}U&4O5Q!}P-5!}P%RfFQ3}f!{_$k!}P'!x6/!#;<&5!x6&4!x6F^p!x;5!#>_+!#>7P!x67!$uF,]O2S:!x1$:p+02=!x699!#6e09O2Q:9!x00!#6^$!x0%1!#K'%S:!$;Z&k!x0%:Q:9!x0%=!x09I!x0<:fJ!x0/!t#-Q3rfJ!x0H5!x016f1Q3zfSfGQ3}fSp+02!&QK$4Q!#6R-5!#6R$6!#6R~!xbrp!#CP/=p!wA$!#6R$h!#[f%4!$-P~!$-P23!#Ng%Q!#[m+!&1lX38!#[mG>!#[m+=!#[m38O2S:;!#[p4<!#[p47O2S:<!#[pU:!#[p+5!#[pt=!#[p6:!#[p39!#[p$:=!#[p;:=!#ZW18!#[p@9O2S:>O3S:?!#[pA:<O2Q!sL22p!t?59!#[p~!#[pP!#?MNnfJ!#?M'J!#?M5J!#?M'I!#5F$;!#\o1!#6q-!$/847!#\b1:7O!$/+;8!#\S8kO2S:@!#\S'mQ:@!u/$!$/+&!#@^-:@!uA&I!#@^&A!#@^1mfIO2Q:A!si/!#[H>8!#[H>8!#[H9:6!#[95:6!#[9$32!s'$!$,m8O2f0!#7#'!#Sz&7!#7f%6!#<_E`p+02_p!#7,/!#F^+!#SzP!#<_66!#<_+_O2S:Bp!#7H&?!#<_8;O2S:C!#<b-!s8$DQ:B!#<e/4p!$;o$p+03!}Y$2O3S:!,HG%2m!#<e$<Q:B!zE%?!#<e8K!#<e;EfL!#<e-!t#-Q3rfL!#<eG7!#<e09f4Q3zfVfJQ3}fVp!$@?$!-_v$3b]S:F!#<j+8!#<j$9!zT%G!#<m}ap!xu5!#LU+!#YqT!#W>+!}-$=!#<m%k!#<m%7!#<m~!#<m&:!-TR%!#<c&:;!#<cX;!#<cGA!#<c+@!#<c3!z|$H!#<c4?!#<c4:O2S:I!#<cU=!#<c+8!#<ct@!#<c6=!#<c3<!#<c%J!#<c<J!#;J1;!#<c@<O2S:KO3S:L!#<cBIO2Q!sL22p!t?5<!t?,S:M!#<f~!#<fq31fMO2S:N!#:N%!$mw$:O!#<l1M!#<l'L!#5M$>!#r]:`!#[^$=!}^$!#<v4:!#<v2D!#<v<;!#<D/9!,\n'30Q9N!u2$!#<i69!uA'L!#<i&P!#<i030fLO2Q:P!si/!#<i>;!#<i>;!#<i:C!#<i6C!#<i%5!s'$!#<i8g03c8!#6|'!#Ug$!#<[Abp!#6n4!#WV+!#iaP!#<[68!xN,aO2S:!sx$>p+02A!#<[8=!#R<0=O2S:RQ:Q!#<X/!$O;$!#<X$!v/$4O3S:S!#;W%o!#<X$>Q:Q!z1%A!#<X8M!#<X;SfN!#<X-!t#-Q3rfN!#<XFS:Tf9O5Q:Gg03cS!wY0!#<>+:Tf9f1O7!y<,@!&f$'5O2!v7/:!yb-2!-RZ+5!vN1!sL/13!&gV'!sL$|!sL9>!&gb'!sL$~!sL3B!|k2:O2Q3zfWfKQ3}fW!{~$O2O3O!-Q++!v<-!#>e}!zzop!#o&/Ap!yV$!#>e$l!#>e%8!#>e~!#>e'!,sQ1:>!#>eX<!#>eGB!#>e+A!#>e&:K!#>X4@!#>X':H!#>KU>!#>K+9!#>KtA!#>K6>!#>K3=!#>K%U!#>K<UQ:M!#>46=O2S:VO3S:W!#>4BHO2Q!sL22pQ:U!#>41=!#Sq~!#Sq{32fN!#Sq'N!#Sq5N!#>''M!#LR+!#Sq/!#8N,!#=y4;!$1U<<O!$\'=<!#>,0M!#>,'1Q9!}q$2!#>,7MQ:OO2S:!'8S$Q:NQ:X!sT/!#=p><!#=p><O!$/}C<O2S:!'7y6:!'7y%!#;&$6!#>#8f0!#8z17O2Q:Y!#8n68O2Q:R!#8b68!#8b0=!#8b88!#8b0=!#8b8=!#8b$ZfNQ3}fZp!$=0$!#8b/8!u=,!tt5!#iJ1>!#:d89!u$1>!u$99!u$1>!u$9>!u$%[fOQ3}f[p!$?Z$!u$09!t~+!#:b|fp+02ep+02dp+0!$jF$!#RS+!$,UT!#w}+Ep+02B!#:b$30!#:b%<!#h8~!#h83>O2S:ZO!#:o0V!#:oX@!#:oGF!#:o+E!#RV3@!$E&6D!#RS4?O2S:[!#;-UB!#;-+=!#;-tE!#;-6B!#;-3A!#;-%\!#;-<\!#:+1@!#RS@AO2S:]O3S:^!#;EB[O2Q!sL22p!t?5A!#;E~!#;E|6fR!#;E'R!#;E5R!#;E'!#K?%C!#RJ:!$>n%B!}_$!#;O4?!#;O<@O2S:_!#;R<@!#;R0!&EY'35Q9j!u;$!#;R7j!uM&Q!#RY&!,tM%!ur+5fQO2Q:`!si/!#;g>@!#;g>@!#;gD!u^$a!#;g6a!#;g%:!s'$!#;g>!#9W,;O2Q!vU+!#9K/<!#9K0A!#9K8<!#9K0A!#9K8A!#9K$^fRQ3}f^p!#te$!#9K/<!ty'!tX5=!tX1B!tX9=!tX1B!tX9B!tX%_fSQ3}f_p!#vj$!tX0!/K$%!#:{}!$E_$p!$G?'p!#;$&!%]y$p!$AfR!#fP+!$p~$!#:{%4!#:{%@!#:{~!#:{3B!x5-!#:x$!-niX3D!#:xGJ!#:x+I!#:x3D!#:x6H!#:x4CO2S:b!#:xUF!#:x+A!#:xtI!#:x6F!#:x3E!#:x%c!#:x<c!#9_1D!#:x@EO2S:dO3S:e!#:xBbO2Q!sL22p!t?5E!#:x~!#:x|:fV!#:x'V!#:x5V!#:x'!$tI%G!#:x:i!#:x$!%rx$!#:x4C!#:x<!-Qu+!#:u5D!#:P/:<!#:u'9Q:<!u8$!#|;7<!uJ&U!#:u&f!#:u19fUO2Q:f!si/!#:u>DO2S:g!#:x<D!#:xD!si$h!#:x6h!#:x%>!s'$!#Oa?!#9++?O2Q!t`1!#8x&@!#8x0E!#8x8E!#8x$bfVQ3}f!#sj%!#8x0@O!#:P/!t0,A!t01F!t09F!t0%cfWQ3}fcp!#pV$!t00!'yt$!#:$|!$JK$p!$Nz&!$X|$p!#N>&!$BI6!#:<@!#az+!t,$J!#:$%8!#:$%D!#:$~!#:$3FO!#:$2d!#:$X!/%kG3!/%k+3M!#:$3HO2S:!'ZT43L!#:'4GO2S:!$l%V!/&,+3!/&,t3!/&,63!/&,33!/&,%:!$l%<:!$jh2H!#:'@IO2S:lO3S:!$l%B:jO2Q:!$l%3!t?4I!#:'~!#:'|>fZ!#:''Z!#:'5Z!#:''Y!#:'$K!#:':!$KL$!#lV$M!#:'4G!#:'<H!#:'>H!#:'0H!#:''=Q:H!u8$!#:'7H!uJ&!,5z%S:n!#:'1=fYO2Q:n!si/!#:'>H!#Mz>!}@$o!#:'B!sL$p!#:'6p!#:'%B!s'$!#:'?!#8_+CO2Q!tC%!#8S2I!#8S$ffZQ3}ffp!#Y^$!#8S/DO!$~u$e4S:q!#8Xy!$L>%p!$\;&np!#Kn/!$926!#8g@!#_k+Pp!y|%0p+03;!t=&G!#s;~!#s;'lO!#8N0i!#8NXK!#8NGQ!#8N+P!#8N3KO2S:r!#8N4O!#8N4JO2S:s!#8NUM!#8N+H!#8NtP!#8N6M!#8N3L!#8N%t!#8N<t!#751K!$1a-u!#8Q6LO2S:vO3S:w!#8QBsO2Q!sL22p!tB5!-~\,S:x!#8T~!#8TrAf]!#8T']!$2z$y!#8W1]!#8W'\!#8W$N!#8W9!$B4%!#C3$!-~T5J!#8W<!{7$z!#8Z<!sF${!#8]-ZO2S:|!#8`%@Q:Z!uD$!#8`7Z!uV&!,Ee$:}O2S:~O2S;0!#8f/@f\O2S;1Q:~!sr/!#8i>K!#8i>K!#KkDKO2S;2O2S;!&Je%;4!#8l-;2!#8l%E!s'$!#8l6fEQ:F!#7U'E!#7UH!/hyVFO9!#821!#8,1mp!#\u/!#8,OVp!#pr/Op+02L!#82%:!t=&F!#82~!#82'iO!#820j!#82XJ!#82GP!#82+O!$+G's!#7}4N!$+G+l!#7pUL!#7p+G!#7ptO!#7p6L!#7p3K!#7p$;5!#7p;;5!#6T1J!#I@7:rO3S;6!#7`BlO2Q!sL22pQ;5Q:u!#7F~!#7FhQ;1Q:}!#7-1\!#7-'[!#7-$M!#7-/F!#H_+o!#7-$L!|Z$!#7-3S;7fI!#71/!#l+%EO!#~]/!&MJ$;8Q!#7:9JO2S;9!#7:-VO2S;:!#7:%?Q:!$4D$!#7:7!%R+%f!,Y7$2S;;!#Ht1?f[O2S;<Q;;!sl/!#FD&EO2O2S;=Q!#7@+|!u<-|!u<3>!sO'!#Gl+!sO$~!sO3?!y]$!/d\2EO2S;@O!#7l8!v#$AO2S;B!#7l%CO2S;D!#7o,AQ;@p+03D!s'$O6S;!sN$FO2S;GO2S;HO2S;IO2S;Jg03eN!#7v&!$Z7$I!$?s%!+Qp$;KQ;7fIg03fn!sN';K!$Dq@3!$m},p!$}z'p!#He&!$Tz6!#7^<!$Dq6H!#>E+!tr$!z;$Np+02Q!$Dq8MO2S;M!z//!s8$NQ;L!$Dt/Fp!#lu$p!#;N&DO3S;O!$Cs$3?!$Dt$NQ;!$L#%Q!$Dt8]!$Dt:;Of^!$Dt,!t#/Q3rf^!$DtF!wU$fA!wH$!wK@3!wP6!#^i+!$A`6!wP=!wK7I!wK,!|,$!$-?+R!wK9N!~Q1NO2S;QQ;P!wH0Gp!#o;$!wT+EO3S;R!vG&@!wH%OQ;P!wH%R!wH9^!wH<Rf_!wH/!t#-Q3rf_!wH/S;S!wK;f0O1!wB~!wB53OCQ!t]5Q!#BQlH!#BQ3!}{op!$4O/Qp!|T$!#BQ$<!t=&!/R%~!/R%':sO!#BQ0!$u>Y!/QtG3!/Qt+3!/Qt':v!#BQ4!/Qj+:!&YkU3!/Q]+3!/Q]t3!/Q]63!/Q]33!/Q]%;!+Y?<;TQ:x!#S%6MO2S;UO3S;!+Y$B:rO2Q;!+Y$3;!+Y$13M!#dT~!#dT|Bf^!#R~'^!#dT5^!#Bs']!#5T$Of2!#Bs,HQ!#;O-Q2uf2!#Bi$f0!#4T8!$Xv$p!#4^-!#Mu,!$?d+!#4^Ff1f0f5!#8p0K!#8p+4O2S;Wp!~['T!#8p8P!#8p0PO2S;XQ;W!#8p/Ip!#}}$p+03Hp+03GO3S;!%pj%3B!#8p$QQ;W!vB%T!#8p8`!#8p;Yfa!#8p-!t#-Q3rfa!#=:8!v|66!w%5!#Qx,!$Cg1!w%Bf2f0f6!v|1L!v|,5O2S;Zp!$0,&U!v|9Q!v|1QO2S;[Q;Z!v|0Jp!#t,$!w0+HO3S;\!u{&C!v|%RQ;Z!v|%U!v|12!v|&a!v|<\fb!v|/!t#-Q3rfb!v|7Q!#;+lL!#;+3!wlop!$4X/Up!vH$!#;+$!/PX%3!/PX~!/PX33N!ve%Q!#;6';!+TkX3!/PUG3!/PU+3!/PU33!/PU63!/PU43OO2S;]!#;MU!/PU+3!/PUt3!/PU63!/PU33!/PU%;^!#;M<^!#:K1!/PU@3!}]$_O3S;`!#;dA;]O2Q!sL22p!t?5Q!#;d~!#;d|Ffb!#;d'b!#;d5!,V-$;aO2O4fa!#4M$Sf6!#;g,LQ!#5{-Q2uf6!#;g+!#7`,!x_$!%m%$p!~|'!#G/+!$,;+!~|Gf4f0f8!#7`0N!#7`+7O2S;!s_$Tp+02W!#7`8SO2S;c!#7c-!s8$dQ;!&/t/3Lp!$'6$p+03Kp+03JO3S;e!#6b%E!#7c$TQ;b!v<%W!#7c04!#7c%c!#7c;efd!#7c-!t#-Q3rfd!#7c0!vn,9!vs6!#J|'!$D7,!vsGf5f1f9!vn1O!vn,8O2S;!&/W$p!#V<$!vn7TO2S;g!vn/TO2Q;f!vk0Mp!$'H$!vw+KO3S;h!uj&F!vk%UQ;f!vk%!t9+!vk%5!vk&d!vk91Q;hfe!vk+1Q!t#/Q3rfe!vk/Q!#;HlP!#;H3:!wi6!#D>+!$Hz1!wiF!#k0+Yp+02V!#;H%!/P8%3!/P8~!/P833RO!#;H2_!#;HX!/P5G3!/P5+3!/P533!/P563!/P543!~:$i!#;HU!/P5+3!/P5t3!/P563!/P533!/P5%;j!#;H<j!#:/1!/P5@3UO2S;kO3S;l!#;HBiO2Q!sL22p!t?5U!#;H~!#;H|Jff!#;H'f!#;H5f!#P-'e!#8/&:!#;E,P!#5}+9O2S;mp!#ud&YQ2uf:!#;R'!#7\$;p!~{5!#GJ+!$Tw6!~{=f7f3f;!#7\0R!t],;O2S;np!#3C&[f4!#7\6W!#L-0WO2Q;n!#7Y/Pp!$&P$p+03Op+03NO3S;o!#6X%I!#7Y$XQ;n!v=%!t6+!#7Y$8!#7Y%g!#7Y84Q;ofh!#7Y'4Q!t#/Q3rfh!#7Y2!u`'S!u`,<O2S;pp!#5s&\f5!u`7X!u`1XO2Q;p!u`0Qp!#Y/$!ul+OO3S;q!t_&J!u`%YQ;p!u`%!t6+!u`%9!u`&h!u`95Q;qfi!u`+5Q!t#/Q3rfi!u`,Q!#:9lT!#:93>p+03=!vV$p!zP'!#?%'!$I32!zPF!#bz+]p+02Z!#:9%!/OV%3!/OV~!/OV33!/OV3;k!#:9X!/OVG3!/OV+3!/OV33!/OV63!/OV43WO2S;!#c&V!/OV+3!/OVt3!/OV63!/OV33!/OV%;!'=o<;!'<Y13!/OV@3YO2S;tO3S;u!#:9BrO2Q!sL22p!t?5Y!#:9~!#:9|Nfj!#:9'j!#:95j!#:9'i!#6z&>!#:9,T!#5x+=!$#6$Z!}\$Q2uf>!#:6+!#6N%U!sT,!'?J$!~2%^f7!#5;$!0}&&Vf!|#%g03hNS;!zL$8!zY$g03ijS;wQ1op+02_f8O3g03kFS;x!sL$p+02\!t5,?O2O4!}d'!#7R0\!#7R0!s5$!s]'@O2S;y!#7_/Up!#U&$p+03Tp+03SO3S;z!#6^%N!#7_$]Q;y!vE%`f9!#7_-=!#7_%l!#7_89Q;zfm!#7_'9Q!t#/Q3rfm!#7_wX!#7_3Bp+03!$;4$!v]$p!#?6/!#SR+!$781!#7s;!#SW+ap+02^!#7_%!/Lv%3!/Lv~!/Lv33ZO2S;{!#7b1t!#7bX!/LvG3!/Lv+3!/Lv33\O2S;|!#7e4!/Ly43[O2S;}!#7eU!/Ly+3!/Lyt3!/Ly63!/Ly33!/Ly%;~!#7e<~!#6L1!/Ly@3]O2S<0O3S<1!#7eB}O2Q!sL22p!t?5]!#7e~!#7e|Rfn!#7e'n!#7e5n!#7e'm!#4F$_fB!#7e,X!#5I+A!#77$^!}b$Q2ufB!$7u&1!-QE%!#7C%Xf:!{`%!#7>$!%]R%!#79'bf;O3Q!#74$;!t@$!t2,B!#74-!se%<!se2cf<!se+<p+02`!se,CO2S<2!%}_&!#7t0`!#7t0`!#7t-DO2S<3!#7t/Yp!#QV$p+03Xp+03WO3S<4!#6s%R!#7t$aQ<3!vT%df=!#7t-A!#7t%p!#7t8=Q<4fq!#7t'=Q!t#/Q3rfq!#7tw\!#7t3!$0V$p!$8a&Cp!#7y&>p!#y<8!#80A!#P++e!xY$!#7t%!/K#%3!/K#~!/K#33^O2S<5!#7t0<0!#7tX!/K#G3!/K#+3!/K#33`!#HX6!/J|43_O2S<6!#7qU!/J|+3!/J|t3!/J|63!/J|33!/J|%<7!#7q;<7!#6X1!/J|@3aO2S<8O3S<9!#7qA<6O2Q!sL22p!t?5a!#7q~!#7q|Vfr!#7q'r!#7q5r!#7q'q!#4C$cfF!#7q,!#Fs,EO2S<:p!#Zc&eQ2ufF!#7t1!#6|$>!#6|1ff?!#6|'?!t2$!s|,FO2S<;!#6|&!sY+gf@!sY+@p!&c0$!sY'GO2S<<!&1-$!#7U0d!#7U0d!#7U-HO2S<=!#7U/]p!#Nr$p+03\p+03[O3S<>!#6T%V!#7U$eQ<=!v8%hfA!#7U-E!#7U%t!#7U8AQ<>fu!#7U'AQ!t#/Q3rfu!#7Uw`!#7U3Jp!$'B'p!$AH'p!#Hd&!#qC6!#7i@!#YE+i!xK$!#7U%T!t=&`!#7U~!#7U3b!v_,!#7R%8!#7RXd!#7RGj!#7R+i!#7R3d!#7R6h!#7R4cO2S<?!#7RUf!#7R+a!#7Rti!#7R6f!#7R3e!#7R%@!#7R<@!#691d!#7R@eO2S<AO3S<B!#7RB?O2Q!sL22p!t?5e!#7R~!#7R|Zfv!#7R'vO1O1S<C!#7U1v!#7U'u!#4C$gfJ!#7U,!#FU,!#zI$!#cy$iQ2ufJ!#7R2!#6j&ifB!#6j'C!sz$!sl,JO2!#6g6g!#6g0g!#6g-KO2S<D!#6g/`p!#QO$p+03_p+03^O3S<!&,5%3Y!#6g$hQ<D!uJ%kfD!#6g-H!#6g%w!#6g8DQ<Efx!#6g'DQ!t#/Q3rfx!#6g0!u@1h!u@1h!u@/LO2S<F!u@0ap!#P6$!uL+_O3S<G!t?&Z!u@%iQ<F!u@%lfE!u@/I!u@&x!u@9EQ<Gfy!u@+EQ!t#/Q3rfy!u@'Q!#9#ld!#9#3Np!$$}&!$$v$p!#9+&Fp!#kF4!#~m6!#9;0!#Ze,mp+02j!#9#%X!t=&d!#9#~!#9#3f!#9#3A!#9#Xh!#9#Gn!#9#+m!#9#3h!#9#6l!#9#4gO2S<!%o}Vj!#9#+e!#9#tm!#9#6j!#9#3i!#9#%I!#9#<I!#7f1h!#9#@iO2S<JO3S<K!#9#BHO2Q!sL22p!t?5i!#9#~!#9#|^fz!#9#'z!#9#$L!#9#1z!#9#'!#gi%kfN!#9#,!#G},!#y5$!#eA$mQ2ufN!#k0'!#610j!#610j!#61-NO2S<M!#61/!s>$_!#61$!|H$aO!&jp%3\!#6-$kQ<!%r+%nfG!#6--L!#6-%{Q43O2S<N!#613H!t6,dp!#S6$!tB+bO3S<Of|!#6O'HQ<!$dQ&]!#6O$|!#6O-!tB%M!tB&|!#7J8I!t?,e!uC%2!tK+cO3S<Pf}!t?+IQ<P!t?&^!t?%}!t?%Q!#7flh!#7f3Rp!#~P&!#~I$p!$=U'p!#kM4!#|B6!#7z1!#ZW'!$<O$n!#7f%\!t=&h!#7f~!#7f3j!#7f3J!#7fXl!#7fF42!#7f'41!#7f3l!#7f540!#7f4kO2S<Q!#7fUn!#7f+i!#7fs!uG$!#7f3n!#7f3m!#7f%R!#7f<R!#6M1l!#7f@mO2S<SO3S<T!#7fBQO2Q!sL22p!t?5m!#7f~!#7f|bf~!#7f'~!#Z;5~!#7c'}!#5v$ofR!#7c,h!#6v+!#y9$2n!}\$Q2ufR!$KQ+EQ1dfO!#5,%~!#5,8L!#5,+hp!#R&$p+03gp+03fO3S<Up!0[k$!#50%LQ<U!#50%aO1Q3r!sE%!#53'!t#+M!t#,ip!#OS$!t3+gO3S<Vp!0[C$!t#&MQ<V!t#&b!t#+BO!'5n%!#62il!#623Vp!#|{&!#|t$p!$8A'p!#ic4!#zm6!#6F1!#Y4+5p+032!#62%`!t=&l!#62~!#623n!#623S!#62W40!#62G6!#62+5!#62240!#6264!#624oO2S<W!#62T42!#62+m!#62t5!#62542!#62241!#62%X!#62<X!#4q040!#62?41O2S<YO3S<Z!#62BWO2Q!sL22p!t?51!#62~!#62|fp!1';$!#65$!s3%!#683!s=,2O4!#3H$!}H%fV!#6>,l!#6>+!#w[%!s'$5Q2ufV!#6>'!#4y'O!#4y+kp!#NU$p+03jp+03i!'`k$!'0n+P!sS,lp!#OR$!s_+j!#G#'e!#59'EO1O5!zc$!$~B'!s/~!s/=fQ1fQ2Vg03l`S<[Q<[Q1EQ2Hfig03n>S<\g03oXS<]p!#7y&!#7r$p+03ff?f>f=p!#I`'fef<f;f:f9f8f7f6p!#{_'p!#6s9!#F;2f5f4f3f2OOf1g0412S<^!tH$O1g042PS<_f0O1Q5fQ1dO1S<`fag043jS<aQ1oO1O7O3i2z3f!'4a%zO2i2{2F!s4%{O2i2|2t6!s4$|O2i2}2t5!s4$}O2i2~2t!#3x$~O2i302t3pB0130O2i312a7!s4$1O2i322a!sl$32O2i332a!sl$33O2i342a!sl$34O2i352a!sl%5O2i362a!|y$36O2i372a1!s4$7O2i382t!sB%8O2i392t!sB%9O2i3:2t!|M$3:!#;`mp!#;`3Zp!$$g&!x#,!wp,!#mn1!#~Y6!#;t1!#[m+9p+03!'14%3!'VH%40!#;`~!#;`242!#;`3Y!#;`X!'VOG4!'VO+4!'VO34!'VO64!'VO4!#Rh$!%|QU4!'VO+4!'VOt4!'VO64!'VO34!'VO%<!%|Q<<!%{814!'VO@45O2S<dO3S<!%|QB<bO2Q<!%|Q3!t?45!#;`~!#;`|jp!1;&$!#;`+G!#;`8G!#;`-!#hx$37fZ!#;`,p!#;`+!#{f%6!}h$Q2ufZ!#;`%MQ!#:F~!#:FIQ!#:A-kQ<\Q!#:7$k!v/'!#:A%!#:7+!#ZH$fg!#:74!#5@6!#:A<!#:7-Q!#:2$kO1Q!#:,%<`fcQ!#9x,p!#9q%p!#9k%p!#9e%p!#9_%p!#9Y%p!#9S%p!#9M%p!#9G%p!#9A%p!#9;%p!#95%p!#9/%p!#9%%p!#8{%p!#8u%!wg~!wgVl!wg,lp!wl1f@!wg'ep+03dfh!wg5[p!wlO!wg6l!wg0d!wg~!wgJ!#=Pmt!#=P3!ui$!w3$\!v\+!vM,!#r?1!$+T6!#=d1!#aW+!wn$!'82%3!'82%44!#=P~!#=P36!#=P3!&#yX4!'82G4!'82+4!'82348!#=P6!'8/447O2S<f!#=PU!'8/+4!'8/t4!'8/64!'8/34!'8/%<g!#=P<g!#<71!'8/@49O2S<hO3S<i!#=PBfO2Q!sL22p!t?5!'8/~!'8/|!'g?$K!#=P-K!#=P8K!#=P-J!#=P$;f^!#=P,t!#=P+!$$5%:!}h$Q2uf^!%B^2!#8^~!#8^Fn!#8^+np+03mp!#8h'fB!#8^&!#Ph%j!#8^4!#521!#8hA!#8^5n!#8^/f!#8^~!#8^B!wV~!wVMo!wV,op!w[1fCf?!wV%!#UE$fk!wV5!#9g6!w[=!wV6o!wV0g!wV~!wVB!#=-mx!#=-3!#Xi$p!$2`'!vJ1!#w_1!$0[6!#=B1!#hS+Ap+03!&xd%3!&xd%48!#=-~!#=-3:!#=-3h!#=-X!&xnG4!&xn+4A!#=-3<!#=-6@!#=-4;O2S<!&=~U4!&y,+4!&y,t4!&y,64!&y,34!&y,%<!&=~<<!&<e14<!#=-@=O2S<lO3S<!&=~B<jO2Q<!&=~3!t?4!&yD~!&yD|42p!1sO$!#=-+O!#=-8O!#=--N!#=-$?fb!#=-,x!#=-+!$+a%>!}h$Q2ufb!#=-~!#=-9!#8M6q!#8M'4!#nQ$p!#8W'fEfA!#8M$!#Nm%m!#8M4!#4|+!#8WF!#8M441!#8M/i!#8M~!#8M:!wE~!wEDr!wE,2!wJ2!0t,$p!#S9'fn!wE5a!wJP!wE62!wE0j!wE~!wE:!#<dm|!#<d3fp!#VZ'p!$9L'!vG+!#nDAp!#<x4!#iW+Ep+03!&zf%40!#<d%!&zf~!&zf34>!#<d3!%m`X4!&zcG4!&zc+4!&zc34!&zc64!&zc44?O2S<n!#<dU!&zc+4!&zct4!&zc64!&zc34!&zc%<o!#<d<o!#;K1!&zc@4AO2S<pO3S<q!#<dBnO2Q!sL22p!t?5!&zc~!&zc|46p!,r'$!#<d+S!#<d8S!#<d-!,-S$3Cff!#<d,|!#<d+!$3?%B!}h$Q2!34w$!#<d~!#<d,!#8<6t!#8<+4p+04!xr$!#8F$fHfDf@p!#N:+p!#8<4!$Ex$p!#8FI!#8<54!#8</l!#8<~!#8<2!w4~!w4;u!w4,5!w92fIfEfAp!#RM'fqf=!w43d!w9P!w465!w40m!w4~!w42!#<Blp+01A!#<E3!#pr,p!#ZK&!vG,!#p\Kp!#<Y&!#hL+Ip+03!&|0%4!&|0%4!&|0~!&|034!&|03<p!#<EX!&|0G4!&|0+4!&|034!&|064H!#<E4CO2S<!%G:U4!&|0+4!&|0t4!&|064!&|034!&|0%<!%G:<<!%Ey14!&|0@4EO2S<tO3S<!%G:B<rO2Q<!%G:3!t?4!&|0~!&|0|4:p!1ux$!#<E+W!#<E8W!#<E-V!#<E$Gfj!#<E+!~h$!#<H+!&|?$!#s4$IQ2ufj!#<H~!#81;w!#81+!$-m$p!#8;'fKfGfCp!#Me+sf?!#812!#J>6!#8;<!#8157!#81/o!#81~!#81&!v{~!v{2x!v{,8!w$2fLfHfDp!#Qg'ftf@f<!v{1g!w$P!v{68!v{0p!v{~!v{&!#;~pE!#;~3!#oV2!vD1!#o@Pp!#gD/!t,$!&~-%4!&~-%4!&~-~!&~-34!&~-3<!%KVX4!&~-G4!&~-+4!&~-34H!#;~6!&~'44GO2S<v!#;~U!&~'+4!&~'t4!&~'64!&~'34!&~'%<w!#;~<w!#:e1!&~'@4IO2S<xO3S<y!#;~BvO2Q!sL22p!t?5!&~'~!&~'|4>p!-<s$!#;~+[!#;~8[!#;~-!&9G$3Kfn!#;~0E!#;~+!+J`%J!}k$Q2ufn!#;~z!#7x6z!#7x+:p+04!|X$!#8&$fNfJfFp!#M8+v!1Wc%!#7x,!$Nx2p!#8&?!#7x5:!#7x/r!#7x~!vj~!vj%{!vj,;!vo2fOfKfGp!#Q%'fwfCf?f;!vj/j!voP!vj6;!vj0s!vj}!#;\pI!#;\2!#in3p!$={/!#iXPp!#f</Qp!&l{$0p!$6Z$!t=$!3#V~!3#V34J!#;\3x!#;\X!&T]G4!&T]+4!3#S34!3#S64!3#S44KO2S<z!#;\U!&Tt+4!&Ttt4!&Tt64!&Tt34!&Tt%<{!#;\<{!#:C1!3#S@4MO2S<|O3S<}!#;\BzO2Q!sL22p!t?5!&U3~!&U3|4Bp!0JP%!#;\'_!#;\8_!#;\-^!#;\$Ofr!#;\0!&eS+4!+pt$!#p|$QQ2ufr!#;\q!#7g6}!#7g+=p+04<p!#7q'fQfMfIp!#L]+y!#{R$!#7g-!$KS2p!#7q?!#7g5=!#7g/u!#7gv!vY{~!vY,>!v^2fRfNfJp!#P='fz!1om'!vY+m!v^P!vY6>!vY0v!vYu!#;:pM!#;:3!#WN,p!#BQ%!$<+,!#W8Kp!#;N&!#e1+Up+03!&Ta%4!&Ta%4!&Ta~!&Ta34!&Ta3<|!#;:X!&TaG4!&Ta+4!&Ta34!&Ta64!&Ta44OO2S<!/itU4!&Ta+4!&Tat4!&Ta64!&Ta34!&Ta%=!/it<=!/h[14!&Ta@4QO2S=1O3S=!/itB<~O2Q=!/it3!t?4!&Ta~!&Ta|4Fp!0h/$!#;:+c!#;:8c!#;:-!&QT$3Sfv!#;:0M!#;:+5!#;:$R!}k$Q2ufv!#;:h!#7V5p+01A!#7Y+@p+04?p!#7c'fTfPfLp!#L,+|!#z'$f<!#7Y+!$IQ2p!#7c?!#7Y5@!#7Y/x!#7Yn!vKuB!vK,A!vP2fUfQfMp!#OW'f}!#yB$f=f9!vK&!$;J-!vPF!vK6A!vK0y!vKm!#:vpQ!#:v3!#VT2p!$$s-!#V>Qp!#d%/Yp+03!&T7%4!&T7%4!&T7~!&T734!&T73=1!#:vX!&T7G4!&T7+4!&T734!&T764!&T744SO2S=3!#:vU!&T7+4!&T7t4!&T764!&T734!&T7%=4!#:v<4!#9]1!&T7@4UO2S=5O3S=!'@`B=3O2Q=!'@`3!t?4!&T7~!&T7|!1tr$g!#:v-g!#:v8g!#:v-!&a_$3Wfz!#:v0Q!#:v+9!#:v$V!}k$Q2ufz!#:v_!#7H9D!#7H+Cp!#QQ%!#7R%fWfSfOp!#O8-1@!#x\$f?f;!#7K&!#\e6!#7U<!#7K5C!#7K/{!#7Kf!v=lE!v=,D!vB2fXfTfPp!#Nt-1A!#wv$!#>1%!v=$3!vBP!v=6D!v=0|!v=e!#:ZpU!#:Z3!#R$2p!#{9-!#QjQp!#c#/]p+03!&TX%4!&TX%4!&TX~!&TX34!&TX3=5!#:ZX!&TXG4!&TX+4!&TX34!&TX64!&TX44WO2S=7!#:ZU!&TX+4!&TXt4!&TX64!&TX34!&TX%=8!#:Z<8!#9A1!&TX@4YO2S=9O3S=:!#:ZB7O2Q!sL22p!t?5!&TX~!&TX|4Np!1xS$!#:Z+k!#:Z8k!#:Z-j!#:Z$[f~!#:Z0!&T9+4!&Tg$!#mg$]Q2uf~!#:ZV!#7:9G!#7:+Fp+04Ep!#7D'fZfVfRp!#NU-1C!#w8$!2Oi&p!$E\5p!#7D?!#7:5F!#7:/~!#7:^!v+cH!v+,G!v12f[fWfSp!#N6-1D!#vR$!#=Y&p!#_&8!v1>!v+6G!v+/p+01@!v/]!#:;pY!#:;3!#@n,!v2'!#ym,!#@UKp!#:O&!#b$+ap+03!&W4%4!&W4%4!&W4~!&W434Z!#:;39!#:;X!&W1G4!&W1+4!&W134!2}%64!&W-44[O2S=;!#:;U!&W-+4!&W-t4!&W-64!&W-34!&W-%=<!#:;<<!#8z1!&W-@4]O2S==O3S=>!#:;B;O2Q!sL22p!t?5!&W-~!&W-|!0}3&!#:;,o!#:;8o!#:;-!&wu$!}H$1C!#:>0Y!#:>+!&W@$!#lk$aQ!,hi%!#:AM!#729J!#72+Ip+04Hp!#7<'f]fYfUp!#40-1F!#uu$!#^4&p!$Cf5p!#7<?!#725I!#722B!#72V!uvZK!uv,Jp!u{1f^fZf!~b$!#MY'1G!#u:$!#=2&p!#^14!u{Bf6!uv4J!uv3C!uvU!#9zp]!#9z3!#@D2p!#gm/!#@'Pp!#a+/ep+03!&Y:%4!&Y:%4!&Y:~!&Y:34^!#9z3=!#9zX!&Y7G4!&Y7+4!&Y734!&Y764!&Y744_O2S=!&HcU4!&Y7+4!&Y7t4!&Y764!&Y734!&Y7%=!&Hc<=!&GJ14!&Y7@4aO2S=AO3S=!&HcB=?O2Q=!&Hc3!t?4!&Y7~!&Y7|4Vp!0Sd$!#9z'!0Yw$!#9z3!s=&!#9z$2!s,%!36^$G!#9z0]!#9z+!'\e%b!}n$!#9z%G!#9zD!#6y9M!#6y+Lp+04Kp!#7''f`f\fXp!#3z-1I!#tZ$!#]C&p!$As5p!#7'?f8!#6y3L!#6y2E!#6yN!ueQN!ue,!$&w%!uj+faf]fYp!#6f-1J!#st$!#<Z&p!$3l0p!ujEf9f5!ue2M!ue3F!ueM!#9Xpa!#9X3!#<l2p!#cA/!#?PT!#`&+ip+03!&[=%4!&[=%4!&[=~!&[=34!&[=3=!&I<X4!&[=G4!&[=+4!&[=34!&[=64!&[=44cO2S=C!#9XU!&[=+4!&[=t4!&[=64!&[=34!&[=%=D!#9X<D!#8?1!&[=@4eO2S=EO3S=F!#9XBCO2Q!sL22p!t?5!&[=~!&[=|4Zp+027!#9X-7!#9X87!#9X-6!#9X$gp+01K!#9X0a!#9X+!'Vo%f!}n$!#9X%K!#9X;!#6h9P!#6h+Op!#aj%!#6r%fcf_f[p!#3l-1L!#s<$!#\R&p!#l~9!#6r<f;f7!#6h1O!#6h2H!#6hF!uTHQ!uT,Pp!uY1fdf`f\p!#6G-1M!#rS$!#<#&p!$1v0p!uYEf<f8f4!uT0P!uT3I!uTE!#96pe!#963!xS-p!#<G&!#b<+!#<-S!#^},mp+03!&[L%4!&[L%4!&[L~!&[L34!&[L3=E!#96X!&[LG4!&[L+4!&[L34!&[L64!&[L44gO2S=G!#96U!&[L+4!&[Lt4!&[L64!&[L34!&[L%=H!#96<H!#7u1!&[L@4iO2S=IO3S=J!#96BGO2Q!sL22p!t?5!&[L~!&[L|4^p!,b/%!#96';!#968;!#96-:!#96$kp+01O!#960e!#96+M!&;&,m!#96%O!#962!#6W9S!#6W+Rp+04Qp!#6a'fffbf^p!#Kk-1O!#qp$!#[U&p!$>/5p!#4$?!3B~&!#6W,R!#6W2K!#6W>!uC?T!uC,Sp!uH1fgfcf_p!#6$-1P!#q/$!#;L&p!#n59!uH=!$0,%3!uC-S!uC3L!uC=!#8lpi!#8l3!x?3p!#P~/!w~Qp!#]o-41p+03!&\R%4!&\R%4!&\R~!&\R34!&\R3=I!#8lX!&\RG5!&\R+5!&\R34!&\R65!&\R44kO2S=K!#8lU!&\R+4!&\Rt5!&\R64!&\R34!&\R%=L!#8l<L!#7S1!&\R@4mO2S=MO3S=N!#8lBKO2Q!sL22p!t?5!&\R~!&\R|4bp+02?!#8l-?!#8l8?!#8l->!#8l$op+01S!#8l0i!#8l+!'Vw%n!}n$!#8l%S!#8l+!#6F6V!#6F+Up+04Tp!#6P'fifefap!#ER-1R!#pC$!#ZX&p!$<35p!#3r?!$Ot%5!#6F,U!#6F2N!#6F6!u26W!u2,Vp!u71fjfff!~R$!#J]'1S!#oW$!#:q&p!#l`4!u7B!$--&OOf2!u2&V!u23O!u25!#8Jpm!#8J3!ur3p!#MK/!wjU!#\a+5p+04!&^j%4!&^j%4!&^j~!&^j34!&^j3=M!#8JW50!#8JG!&^j+5!&^j35!&^j65!&^j44oO2S=O!#8JT5!&^j+4!&^jt5!&^j65!&^j35!&^j%=P!#8J<P!#7105!&^j@51O2S=QO3S=R!#8JBOO2Q!sL22p!t?5!&^j~!&^j|!0^A&!#8J,!&^j82!&^j-2!&^j$!}H$1W!#8J0m!#8J+!&^p$!#gL$5!#8J%W!#8J'!#65-Y!#65+Xp+04Wp!#3K'flfhfdp!#Dz-1U!#nk$!#Y[&p!$:45p!#3d?!$MS&OOf4!#65%X!#652Q!#65-Q2JQ2!$;K,Yp!ty1fmfifep!#Fu-1V!#mz$!#:9&p!$'q0p!tyE!$'y&OOf5!tt&Y!tt%1!tt+R!tt,!+zpop+021!#7~3Zp!ur5!#LZ+!uYU!#[Q+9p+04!&[0%4!&[0%50!#7~~!#7~252!#7~3!2:,X5!&[0G5!&[0+5!&[0354O2S=S!#8%4!&[3453O2S=T!#8%U!&[3+5!&[3t5!&[365!&[335!&[3%=!-$`<=!-#^15!&[3@55O2S=VO3S=!-$wB=TO2Q=!-$w3!t?4!&[3~!&[3|4jp+02!&[3-2!&[382!&[3-2!&[3$47!+|+-p!/+//!$R8$!~_$6!}q$Q!+|21yQ1dg045NS=Y!'7|,45O!'7|-!s5$=!'l7%!2wW$S=ZQ!sY1!-vM0!s5%!tU'Z!s3'f!u3$S=[g046m!6/-'!{?$O!-m9%f!wY$S=\f}f3f2g048K!#40'<!~]$p+04\!#4:&5!#?+$p+04op+04m!vp'!$5h+4`f3f2f0O@O3i3;2HopB013;i3<2_H!s2$<i3=2H!&kX$=i3>1a!s1$>Q1dQ=ZQ=[Q=!,s]$h!#9#$!#PV%<f!z'4!s++13>p,8LAW_KEEPp!#G9&5p!#6M4!u/$Yp!#7O&6!sD01S!sI1!#`S$g04:6Q=X!tV%!s:%f0p!21U&Df~OGQ1A!#95%!tA/!sv3!tA%O7!#98&!sS0!tU3YQ20O7O2!t%0!#[A'1T!wR+Zp!#9r&7!t%1!#[n+!s'$:!s]'4Z!t%$!#;_p3!#;_3!yN$[p!#;i/!#Ln+!$05,p!#;iH!#^:+;p+048!#;_%f!#;_%2!#;_~!#;_&=S!#;U1!4`lX56!#;UG<!#;U+;!#;U36!#LU6:!#;R'=V!#;EU8!#;E+3!#;Et;!#;E68!#;E37!#;E%]!#;E<]!#:+16!#;E@7O2O3S=!-$tB=VO2Q=!-$t3!t<47!#;B~!#;B|lp!,T]%!#;B'I!#;B8I!#;B-H!#;B$9!#I^+!~63fpflfhp!~</1Y!#~B$!#KV&p!~OT!$;f&OOf8!#I^%\!#I^$4!#I^'U!#I^+S=_!#=10!/%<+4[!#N1$8p+04;Q2uQ=_!#N/&!#6W+!#j|'!|V%!#;?+!uZ$9!#6W0!#kV+!s'$=p!1TG%4]Q20O!#7s$!#6FY!#5<$!#[++>p+05!wH$^!ta+;O@!#8c/!#[_+?p+055p+04_!t]$!sm$!#88$1EQ1d!tr%1wQ1cg04:WO2S=`!#47$1{Q14Q14g04<9S=aQ!6<n,Q1[Q3{!~P$3f0!}d$40!s5-4S=b!#@0-<O2O3i3?2pnpB013!te%!t6$g04<PS=cQ1?!v#-+!%FO$!si-;O2S=d!ti%=cQ2<!vK0!sV'=!sV/O3!,<4+=dO!,<$+!t74O!3?d$4!te%!}[0Q!#;[o8!#;[3ap+04`!wh+!xC$!#;e+!$/p2p!$E'5p!|K0!#aP+@p+04!-i9%4!-i9%57!#P<~!#P<39!vb,!#;e$!s@+8!s>+!#;oQ!-iMG5!-iM+5!-iM35;!#;o6!-iJ45:O2S=e!#;|U!-iJ+5!-iJt5!-iJ65!-iJ35!-iJ%=f!#;|<f!#:f1!-iJ@5<O2S=gO3S=h!#<#BeO2Q!sL22p!t?5<!#<#~!#<#{51p!,@F%!#<#'N!#<#8N!#<#-!'_B$4>!#<#+!~Z3fufqfmp!~`/1^!#r,$!#^c&p!~sT!$N&&OOf=!#<#%a!#<#$9!#<#'Z!#<#-i!#<#0!-eo+4!'`d$!#9P$@Q2uQ=i!#<#4!#ax+Ap+057p!u_'!uZ$>!#9s1`Q!#9f2Q!#9a$!#970?O2S=j!#qP$!#94$8!#8Y'!#7v2A!#9/0>O2S=k!#9/=A!#9/0>!#9/1k!#9/;A!#9/08O!#9/3!u]+a!u]I@O2!uZ/9!uZ<BO1Q=j!uK>B!uK1?!uK2j!uK<B!uK19!uI3!#;Rl<!#;R3!tO$!vN$!z,$bp!#;W&!|<$!u?$!$2S2p!{q?!#P9+Dp+04A!#;R%o!#;R%;!#;R~!#;R3=!y,-!#P9$g!#;HX?!#;HGE!#;H+D!#;H3?!#;H6C!#;H4!|J$!,`~U5A!#;H+<!#;HtD!#;H6A!#;H3@!#;H%m!#;H<m!#:/1?!#;H@@O2S=nO3S=o!#;HBlO2Q!sL22p!t?5@!#;H~!#;H|5p!0v4$!#;H+R!#;H8R!#;H-!-RK$4!%VI,!~P3fyfufqp!~V/1b!#s>$!#;J&p!~iT!$-t&OOfA!#;H%e!#;H$=!#;H'^!#;H-p!#;H0<!#;H+!'ef$!#qS$DQ2uQ=p!$0v+!#8;&c!#8;HCO2S=q!#8>-<!#8>;E!#:r0BO2S=r!#8M=E!#8M0B!#8M1r!#8M;E!#8M0<O!#8M1!uH@D!#:]0=!uE<FO1Q=q!u6>F!u61C!u62q!u6<F!u61=!u41!#:[l@!#:[3ip+04hp+04gp!#~r%!#:`$ap!#}H5p!{+D!#XY+Hp+04E!#:[$53!#:[%?!#:[~!#:[3A!xp-!#:[$n!#:[XC!#:[GI!#:[+H!#:[3C!#:[6G!#:[4!|3$!-,MU5E!#:[+@!#:[tH!#:[6E!#:[3D!#:[%!-,M<=!-+115C!#:[@DO2S=uO3S=v!#:[BsO2Q!sL22p!t?5D!#:[~!#:[|9p!0NM%!#:['V!#:[8V!#:[-!-R-$4F!#:[+!~P3f}fyfup!~V/1ffq!#:]-p!~iT!$/@&OOfE!#:[%i!#:[$A!#:['b!#:[-w!#:[0@!#:[+!'ir$!#e0$HQ2uQ=w!#:[+!#7~>FO2S=x!#8%-?!#8%;IO1Q=x!#8%=I!#8%0F!#8%1x!#8%;I!#8%0@O!#8%/!tY6J!#;{0GO2S=y!th>J!th1G!th2y!th<J!th1AO!#9iwD!#9i3mp!#l4%4kp!#|h%!#9n$!td$!#vm6!z:A!#V>+Lp+04I!#9i%7!#9i%C!#9i~!#9i3EO!#9i2u!#9iX!6pUG5!6pU+5!6pU35G!#9i6K!#9i4!|7$!&=}U5I!#9i+!6p5t5L!#9i6!6p035!6p0%=!&=}<=!&<d15!6oi@5HO2S=|O3S=!&=}B=zO2Q=!&=}3!t?4H!#9i~!#9i|=p!0$p$!#9i+Z!#9i8Z!#9i-!-Ql$4!%Eb,!~P61Bf}fyp!~Y/1j!#b$$!#9n&p!~lT!$B0&OOfI!#9l%m!#9l$E!#9l'!'Nf,S=!%\/02D!#9l+l!#9l$Ip!%SR$uQ=!%\0+!#7[5L!#7[0!2>+'!#7X7M!#7X0J!#7X0!sm-JO2!#7d;M!#7d0DO!#9L0!tD5N!tD1K!tD<K!tD>N!tD1!#5D,!#9$l!,}T3!$6o2np!#9,&ip!#t54!yNF!#Sv+Pp+04!-R3%5!-R3%5G!#9$~!#9$3IO!#9$2!&;kX5!-R=G5!-R=+5!-R=35K!#9$6!-R:45JO2S>0!#9$U!-R:+5!-R:t5!-R:65!-R:35!-R:%>1!#9$;>1!#7g1K!#9$@LO2O3S>!&;hB>0O2Q>!&;h3!t<4L!#8}~!#8}|Ap+02^!#8}-^!#8}8^!#8}-!,~=$4!%B/+!~M7!31H$Bf}p!~Y/1n!#_`$!#9&&p!~lT!#tO&OOfM!#9$$5!'Jf%I!#9$'!'FJ,S>3!#9$0!-<k+50!#9$$Mp!%RX$uQ>3!#9$-!#774P!#770M!#77;N!#77=Q!#770H!xx%g04<!v?$m!s;$p+05Gp+05F!|`&sp+05DO1O1S>4!s:&w!s:-5!s:&p!s:-6!s:&h!s:-7!s:&b!s:-8p!,@h%1MO;!#4==p!0uj%5!'-w+5I!yQ,c!st%9O2!21@$!s:+g04>OS>:!s:/!#Yl&!0j,1!sn-;O2!vH$6D!sr2@6S><!s:/!#4x&i3@2p!|x$3@O2i3A2!3yL$3!%Cs%!uM0d!s%$!uM+!t^&J!4bl35J!wH/!2:c$!wE-!s7/p!s73h!s73b!s7+!4xO'!v/+4=!s51>!uY4!4bm6!4NW&!yQ$!u$&HQ>4Q>5Q>6Q>7Q>8O6!xO$!+ly,!xN<!#<E$!2yM+5J!xN,!0k=&!xK+!0m+$!xF+d!xF-I!xF6!sf&!xC1!sj&<!s5/!#:8-3@!uc%!x2E20!#MF'!x24K!x2/G!x23G!x23G!x23G!x23G!x23d!x21d!x21d!x2L!4Sf%5I!u$/E!u$3E!u$3E!u$3E!u$3!0D<$!xx$b!+b1pp+02!&Xu35!$[W$p!$>C%53p!#D:/!#|p6!#8[@!#V<+Up+04!&Xu%5!&Xu%5!&Xu~!&Xu35!&Xu3!s@+!3{p/!#D:N!&Y#G5!&Y#+5!&Y#35!&Y#65!&Y#45OO2S>=!#D:U!&Y#+5!&Y#t5!&Y#65!&Y#35!&Y#%>>!#D:<>!#B|1!&Y#@5QO2S>?O3S>@!#D=B=O2Q!sL22p!t?5!&Y#~!&Y#|5F!#9f$2Q>9!#D1'>;!#C}&!&Xg$4!%==+!~B7!2n@$Gp!3Dt%!~Q,23f~fzfvfrfnfjf!#au+!~dLfb!%&?$OOfR!#D$%6!#D$$N!#D$'!'<u,S>A!#D$0!&Z_+5!&Z_$!#iz$UQ2uQ>A!#D$'!#;c=2p!#`O1!#;c+!,uS%!#;c+!s7$!#;c+!s5%!#`_'!#;c3!,v;&!#;c/!sj&<!s5/!#;cY3!tJ&N!#;c4N!#9a-J!#9a2J!#9a2J!#9a2J!#9a2!0?F$!#;c,gO!#;c/!s5&>!s5/!#;cF21!u$&L!u$/H!u$3H!u$3H!u$3H!u$3!s7$!#;c$e!#;c'!vk=4!#Sn'!vk4O!ti/K!ti3K!ti3K!ti3K!ti3K!vk3h!vk1h!vk1h!vkL2!u$&M!u$/I!u$3I!u$3I!u$3I!u$3I!vk,fO!'B7p2!&]M35:p!#vh%58p!$CM%53p!$XX&!$%c6!#3|@!#\b+Yp+04!&]M%5!&]M%5!&]M~!&]M35!&]M3>?!#?DX!&]MG5!&]M+5!&]M35!&]M65!&]M45SO2S>!7--U5!&]M+5!&]Mt5!&]M65!&]M35!&]M%>!7--<>!7+m15!&]M@5U!#\X$D!#?ABBO2Q!sL22p!t<5!&]J~!&]J|5J!#88$!#\X,!&]J82!&]J-2!&]J$4!%B#+!~M7!3g;$!#?^'!~\,!2B+$C!#?^-!~rU!%Vy$fZOOfV!#?\%!'@Y%R!#?\&23!#?\-E!#?\0!&_E+5!&_E$!#oj$YQ2uQ>E!#?\8!#9d06!|z&Q!#9d4Q!#7b-M!#7b2M!#7b2M!#7b2M!#7b2M!#9d2j!#9d0j!#9d0j!#9dK!u$'P!u$/L!u$3L!u$3L!u$3L!u$3L!#9d+iO5p,7PTR_SDX!uD$!tr%!#60'!#5z&!zS'!sF'S>FO1!vf03!sY0wQ!sG'w!sG9p!sG+p!sG9h!sG+h!sG-!sD'b!sD+!wK+3!}o'!u2;Np!0Y>%>G!u2-N!u27G!u2-N!u27G!u2-N!u27G!u2-N!u24G!u2-N!u2,Q!#>8oV!#>83?p+05>p!#{<%5<p!~s/!#Ve$!$-76!~]<!#Vj+^p+04!2M[%5!2M[%5!2M[~!2M[35WO!#>81!s@+!2MXZ5!2MXG5!2MX+5!2MX35!2MX65!2MX45XO2S>H!#>BU!2MX+5!2MXt5!2MX65!2MX35!2MX%>!,J`<>!,IG15!2MX@5ZO2S>JO3S>!,J`B>HO2Q>!,J`3!t?4Z!#>E~!#>E|Op!0tv$!#>E+l!#>E8l!#>E-k!#>E$\!#>E+!~Z6!3f^$Pp!3O~%!~i,!1l5$Hp!6+W+{fwfsfo!#3,Tfk!%l'$OOf[!#>K%?!#>K$W!#>K'8!#>K-L!#>K0V!#>K+!-8I$!#u:$^Q2uQ>L!$TP/!#8>2Pp!/[E$!#8;,P!#8;4!sV,Qp!0{9$S>M!#8M,Q!#8M6M!#8M,Q!#8M6M!#8M,Q!#8M3M!#8M,Q!#8M0!tg7Rp!/;}$S>N!tg-R!tg7N!tg-R!tg7N!tg-R!tg4N!tg-R!tg'Q!#:4oZ!#:43Cp+05Bp!#|K%5@p!#:9&;p!#Em%!$/C7!zA<!#QP+bp+04_!#:4%M!t=&Y!#:4~!#:43[O2S>O!#:70>!,M#X5]!#:,Gc!#:,+b!#:,3]O2S>P!#:04a!#:04\O2S>!,M&U5_!#:0+Z!#:0tb!#:06!2;#$S>RO1S>S!#:6+!5Yb$S>!/,{<>!/+y15!&_o,O2S>U!#:94^O2S>VO3S>!%M8B>QO2Q>!%M83!tB4^!tB,S>X!sO%S>Y!#:?~!#:?lSp!/YS$!#:?'30!#:?7!s=&!#:?%o!#:?$`!#:?+!~e6!3cN$!#:D'!~t,2@!#:S&!#:D4p!#3;Sfo!#:D$OOf_!#:B%!'-m%[!#:B'<!#:B-Z!#:B0Z!#:B+!/D9$!#kO$bQ2uQ>Z!#:B4!#8%,Tp!/Ei$!#7~,T!#7~4!sV,Up!/At%>[!#88,U!#886[!#88,U!#883[!#88,U!#88-!tD7Vp!1dU%>\!tD-V!tD7\!tD-V!tD4\!tD-!sD$!#9Tr^!#9T3!$22$p+05Ep+05Dp!#9Y&?p!#qF8!ySB!#XF+fp+04c!#9T%Q!t=&]!#9T~!#9T3_O2S>]!#9T1!0M4X5aO8S>^!#9WEg!#9W+f!#9W3aO2S>_!#9W4e!#9W4`O2S>!8%BU5c!#9W+^!#9Wtf!#9W6c!#La3b!#9Q%a!#9Q1S>bQ!#9T+a!#881!&_I,S>cO2S>d!#9W4bO2S>eO3S>f!#9WB`O2Q!sL22p!tE5b!tE/g!tw'h!#9W~!#9WlWp!/>N$!#9W+4!#9W84!#9W,3!-HP$4d!#9W+!~h6!4~T,Tp!~w/2D!#M1/!#9\2p!#3ASfs!#9\$OOfc!#9Z%!'&p%_!#9Z'!'&p,S>!%6j1^!#9Z+!/<[$!#eM$fQ2uQ>i!#9Z4!#7d,Xp!/>0$!#7a,X!#7a4!sV,Yp!1C$$S>j!#7s,Y!#7s3j!#7s,Y!#7s+!sy7Zp!/-y%>k!sy-Z!sy4k!sy-!4p='!#8llb!#8l3Kp!#k0%5Ip!$D4&Dp!#?t&!#v$6!xe@!#Rb,jp+04g!#8l%U!t=&a!#8l~!#8l3cO2S>!/~V1>e!#8lXeO8S>m!#8lEk!#8l+j!#8l3eO2S>n!#8l4i!#8l4dO2S>o!#8lUg!#8l+b!#8ltj!#8l6g!#8l3f!#8l%p!#8l3q!#8l,p!#7M1!&^],S>rO2S>s!#8l4fO2S>tO3S>!+N,B>oO2Q>!+N,3!tE4f!tE/!$xj%S>w!#8l~!#8ll[p!/7l$!#8l+8!#8l88!#8l-7!#8l$h!#8l+!~h6!4w@,Xp!~w/!&K7%!#8q=p!#3DS!#_G$fkOOfg!#8o%K!#8o$c!#8o'D!#8o-x!#8o0!2F5+5J!#8o$gp+04jQ2uQ>x!#8o4!#7D,\p!/+P$!#7A,\!#7A1!sS,]p!1=&$!#7P,]!sS$:F!#7Pm!&^+35Np!#t,%5Lp!wu'!#=h+!#o6+;p!wAH!#Ok,!%tJ$!#7P%!&^+%5!&^+~!&^+'>t!#7C1!%0IYhO8S>y!#7CE!&]}+5!&]}35hO2S>z!#7C4!&^$45gO2S>{!#7CU!&^$+5!&^$t5!&^$65!&^$35!&^$%>|!#7C3}!#7C,|!#5|1!&^',S>~O2S?0!#7C4iO2S?1O3S?!$cnC{O2Q?!$cn4!tE3!&^1,S?!#nx%S?4!#7C~!#7Cl^p!/7S%?5!#7F+;O1O1S?6!#7I4!s@&7O2S?8!#7O$!&^C$4!,\#+!~g71cp!4o8&[p!~v/2!sD$Wp!4W,&!$-v01Cf~p!#3CS!$/A&OOfj!#7O%N!#7O$f!#7O'G!#7O,?9ORS?:!#7R-!&`M+5MO2S?;!#D_'mQ2uQ?9O1O6Q:q!$-V%2V!s/~!s/H!&_Y&1gQ1g!s/$!/cA&1E!&=/-5`p+05_p!xi&5]p!2ZQ&1p!$e@&Yp!#KZ%2]p!2[g&ep!54{&!s:$Yp!4EK&Qp!#uY%!#8N7!#I/1!xe+!4F&$Ip!4t^&AOOf|!wr&`!wr%x!wr+Y!&=Y,!u><fAf@f?p!u5+f>f=!+y%-p!tuTf6!'C_$!&PI+5`O1f1Q<`f0!&A2/1AQ26f1!#94%!#<>W3!to$!#xL$f0p+06!{2$!uW$!uf$<!%s-%!%tg'!#xy,!s'$?!s]$5_!&+=&g04A^S?<!$3s$5j!sJ&!7iU->!7B`$3!7Ue'2[!s5&!#;M%!2[~,p+03!1N|$?=O2S?>Q1BQ?=!#6W+nO2S??!#;u,!s@$!#3G2!1OP%S?@O2S?A!se,mO2S?B!#<L-!#<IF!#4v&60!t'%2S?CO8!#=+I60!#qeB2p+06!&Pn+6!#5z,O!v&%D!#<f060O2S?EQ!s>$1q!tn,2!sZ%2S?F!#=M&64!vA9!,A?&2S?G!#=l1oO2S?HQ!s>$1rQ?F!#=mF!yd$!&Q]+5mQ1CQ?@!#=nj1!zk%!u`+1p!-KJ%?I!#>%36!&Qq36!&Qq%?!1Yu<?!1X\16!&Qq,S?KO!$,r%!wa,P!wa%L!w\,!z0$MO3S?!&cP3!2\c&!yV$!2\y$?O!s<3mO3S?P!s90oO3S?!8$?+DQ?OQ?PO2Q1HQ?GQ?HO2Q!t<2?Q!uB5!&RtY!sF2!0+m&!+GJe!s-$!y^&!,Cd6i3B2a0!s4$B!s<&!,p:,!s-$:p+01c!#;d~!#;dI!#;[K!#;V05\p!2o%&0p!2nc%5Xp!#co%2\p!4pt/!#Q90!#ub,!#;VN5Ep!#Q\5OOf{!#9p%_!#;[$w!#;['X!#;[6!u>8!#;^&!u8%!#;^6!txQ!#;^5_!#;^|6p!#D-'!#4x$4p!uZ'\p+05;!#;^3!#D[+!s'$>!#;^$^!&@u'!#;Y'i!sE&!#;Y6K!#;Y0K!#;Y:L!#3r$RO2S?SQ1BQ?RQ?!4t^-!#817!1ar&?TO2S?U!#8/+lO2S?V!#;LZ5o!t'%2S?W!#;LK5o!#;LG!6Wr+64!uu,N!uu%X!#:F$?HQ!s1$1qQ?I!#;,'3!uz9N!#;,+Y!se&?Q!s1$1r!se$!#:xI!6X2+5lQ1CQ?T!#:xo4Q?C!#:f4!6X436!6X4%?Z!#:f<Z!#8J05!6X4,S?[!#:f'?DQ?EO3S?\!#:J>L!#:J%]!s<3mO3S?^!s90oO3S?_O!#:J,]Q?!2uS%?YQ??O2Q!t<2?_Q?ZQ?K!#:3~!#:3lp!#:,7p+01_!#9}~!#9}@!#9tK!#7W05[p!3%r%!%%4$kp!#9o%5Vp!/Rv%!3'0$!#SY0!#SJ1!#9oO!#vh$!#S|/OOfz!#8'%^!#9q$v!#9q'W!#9q6!u;=!#9t$!u8%!#9t6!txQ!#9t5^!#9t|5p!#Vw'!#3t$3p!u]'[p+05:!#9t3!#WL+!s'$!#O3$5]!#9t4h!sE&!#9t6J!#9t0J!#9t:K!#6}$`O2Q1BQ?`Q?!$Rh+!#9q9!,{E%S?aO2S?b!#9q+kO2S?c!#9q[n!t'%2S?d!#9qLn!#9qG4!#9q+3Q?=!#8{+=!#9b%C!#9b'2Q?A!sF&B!s1%1r!sF$!#9CI0!#9C+kQ1CQ?a!#9Co3Q?W!#9C40!#d-3o!#9C%e!#9C<!9IB15n!#9C-f!#9C+XQ?HO3S?g!#9C>K!#9C%h!s<3mO3S?i!s90oO3S?jO!#9C,hQ?i!#9C%AQ?BO2Q!t<2?jQ?eQ?[!#9C~!#9Czp+01[!#9;~!#9;7!#92K!#6p05Zp!%&q%!3;j$jp!#9,%5Up!/eX%!3g1$bp!4/>&!s:$Vp!6wy-!#9,O5Cp!7Od/Bf}OOfy!#7A%]!#92$u!#92'V!#926!u;L!#956!t{Q!#955]!#95|4p!#i%'!#Y}%p!u`'Zp+059!#953!#iV+!s'$!#Lb$5\!#954g!sE&!#956I!#950I!#95:J!#95$!4bw%?kQ?cO!#95A!sY&lO2S?mO2S?n!#98+jO2S?o!#98[m!t-%2S?p!#98Lm!#98G3!#98+2Q?R!#8p+R!#98%W!#98'1Q?U!sF&V!s1%1r!sF$!#98H5o!#98+jQ1CQ?m!#98o2Q?d!#v@4o!#983n!#98%q!#98<q!#981!'B;,S?r!#98+=Q??O3S?s!#98>J!#98%t!s<3mO3S?u!s90oO3S?vO!#98,tQ?u!#98%UQ?VO2Q!t<2?vQ?qQ?f!#98~!#98rp+02K!#90~!#90-!#9#K!#6e05Yp!#rY-1ip!#8z%5Tp!0-P%!#rY@1!$<S;!#8z:5Bp!#rY0f|OOfx!#73%!&fV%t!#9#'U!#9#6!u;Q!#9&4!t~Q!#9&5\!#9&|!~/$!#{$$!#X/%p!uc'Yp+058!#9&3!#{U+!s'$!#Kp$5[!#9&4f!sE&!#9&,!v?$!#9,%H!#9,0H!#9,:I!#8R$w!#9,%wQ?oO!#9,A!2Vf&?xO2S?yQ?1!#8u[l!sv%2S?z!#8uLl!#8uG!'U\+61Q?`!#8U+`!#8u%d!#8u'0Q?b!sF&c!s1%1r!sF$!#8uI!'UI+5iQ1CQ?x!#8uo1Q?p!#8u4!'UK35!'UK%?!%~u<?!%}\2!'UK,S?!4jT+!#c~$3S?}!#8u>I!#8u%~!s<3mO3S@0!s90oO3S@1O!#8u,~Q@0!#8u%bQ?cO2Q!t<2@1Q?{Q?r!#8u~!#8ujp+01W!#8m~!#8dN!#6J0!$+'$!#ob'1hp!#6J%5Sp!0Bp%!#ob@!$yd$!#8_N5Ap!$B@2OOfw!#6m%[!#8d$s!#8d'T!#8d6!u;V!#8g2!u%Q!#8g5[!#8g|2p!$4d'!#WS%p!uf'Xp+057!#8g3!$59+!s'$!#KJ$5Z!#8g4!#9=$!#8g3X!#8g%G!#8g0G!#8g:HO1O1S@!}h$BQ@2Q?!}u,!#8g9!sY&3O2S@4O2S@5Q>z!#8j[k!sy%2S@6!#8jLk!#8jG!7_$+60Q?k!#8J+k!#8j%p!#8j&5oQ?n!sF&!s1&1r!sF$!#8jI!7^j+5hQ1CQ@4!#8jo0Q?z!#8j4!7^l35!7^l%@!/wx<@!/v_15!7^l,S@8!#8j+`Q?VO3S@9!#8j>H!#8j$@:!s<3mO3S@;!s90oO3S@<!ys+DQ@:Q@;!#8j%nQ?oO2Q!t<2@<Q@7Q?|!#8j~!#8jbp+01S!#8bx!#8YK!#6?05Wp!#nG-1gp!#6?%!%-2$!sD$!#nG?1Kp!#8TQ!$xg$!#nG&fzOOfv!#6\%Z!#8V$r!#8V'S!#8V6!u8[!#8Y0!u%Q!#8Y5Z!#8Y|!|{$!$F:$!#Vt%p!ui'Wp+056!#8Y3!$Fg+!s'$!#Jy$5Y!#8Y4d!sE&!#8Y1W!#8Y%F!#8Y0F!#8Y:!586$@=!#8Y%=Q>zO!#8YA!sY&>O2S@?O2S@@!$MY$!#8YXj!sy%2S@A!#8YLj!#8YG0!$Sj+oQ?w!#89+!9la$Q?z!#8Y'nQ?y!sF&1!s1%1r!sF$!#8YIl!#8Y+gQ1CQ@?!#8Yn5oQ@6!#8Y4l!#8Y3k!#8Y%B!#8Y<B!#8Y1j!#8Y-!5<M+!#bC$3S@D!#8Y>G!#8Y%E!s<3mO3S@F!s90oO3S@GO!#8Y,EQ@F!#8Y%!#Px%!t<2@GQ@BQ@8!#8Y~!#8YZp+01O!#8Qo!#8HK!#6105Vp!#kH-1fp!#61%!%A=$!sD$!#m]?1Jp!#8CQ5?p!#m],fyOOfu!#6K%!'en%q!#8H'R!#8H6!u8`!#8K-!u+Q!#8K5Y!#8K|!~w$!$WZ$!#VJ%p!ul'Vp+055!#8K3!$X/+!s'$!#J]$5X!#8K4c!sE&!#8K1V!#8K%E!#8K0E!#8K:!4Ne$@H!#8K%HQ>!0Rz-!#8K7!3M}%S@IO2S@JQ>t!#8H[i!sv%2S@K!#8HLi!#8HF5o!#8H+nQ@2!#8$'!#La$qQ@6!#8H'mQ@5!sF%>z!s1%1r!sF$!#8HIk!#8H+fQ1CQ@I!#8HonQ@A!#8H4k!#8H3j!#8H%!+24<@LQ?!%TO'!#aD%3S@M!#8->F!#8-%N!s<3mO3S@O!s90!st$!5xW+DQ@NQ@!5}L%!#P<&!t<2@PQ@LQ@C!#8-~!#8-Rp+01!#l|g!#7uK!#5^05Up!#j>-1!~w$Qp!%Rd&!sD$!#lS?1Ip!#7pQ5>p!#lS,fxOOft!#5u%!'x[%p!#7u'Q!#7u6!u8e!#7x+!u/Q!#7x5X!#7x{2op!$hO'!#UX%p!uo'Up+054!#7x3!$h|+!s'$!#I|%W!#7x4b!sE&!#7x1U!#7x%D!#7x0D!#7x:E!#7x$Q!#7x%Q!$u/0!#7x7!sY&RO2S@SO2S@T!$uT1!#7{Oh!sy%2S@UO8Q!$uaB2p!$ua1Q@=O2S@V!#76&!$8H%@A!#7V'lQ@@!#7V%{!s1%1r!sF$!#7VI!$uN1Q@S!#7VomQ@K!#7V$!$tq'!$tL&!#_O%3S@W!#6r>E!#6r%X!s<3mO3S@Y!s90oO3S@!2jr+DQ@XQ@Y!#6r%!#NU%!t<2@ZQ!$tbJO!#6iyp+01G!#6a]!#6XK!#4A05Tp!66</dp!#4A%!%ep$!sD$!#jG?1Hp!#6SQ5=p!%?T/OOfs!#4U%W!#6X$o!#6X'P!#6X6!u8j!#6[&!u2Q!#6[5W!#6[|np!$x#+!#SZ$p!ur'Tp+053!#6[3!%14+!s'$!#H4%V!#6[4a!sE&!#6[1T!#6[%C!#6[0C!#6[:!&[9$@!4Lh%@[Q>nO!#6[A!sY&\O2S@]O2S@^!%7r$!#6[Xg!sy%2S@_!#GXLg!#GXG!8c:+5lQ@HO2S@`!#6c&H!#7'%K!#7''kQ@J!#7'%t!s1$S@aQ1r!sI$!#7-I!8c&+5dQ1CQ@]!#7-olQ@U!#G^4!8c+35!8c+%@b!#G^<b!sT$!#Y$+!8c+,S@c!#Gx'!#^z$3S@d!#8+>D!#8+%e!s<3mO3S@f!s90oO3S@gO!#8+,eQ@f!#8+%!#N9%!t<2@gQ@bQ>~!#Gx~!#GxBp+01C!#8,T!#7|K!#5e05Sp!#gX-!%'R$!$~?'2!sD$!#ij?!&5O$!#7wN!%vq$!&5r%OOfr!#5s%!+P?%n!#7y'O!#7y6!u5o!#7|$!u2Q!#7|5V!#7||mp!%AX'!#S6%p!uu'Sp+052!#7|3!%B,+!s'$!#H8%U!#7|4`!sE&!#7|1S!#7|%B!#7|0B!#7|:C!#7I$h!#7|%hQ>!$5<C!+I9%S@iO2S@jQ>l!#7y[f!sv%2S@k!#7yLf!#7yGl!#7y+kQ@QO2S@l!#7Y&Q!#7y%U!#7y'jQ@TO2S@m!sI$n!s4&nQ1r!sL$!#7|$S@o!#8#Ch!#8#+cQ1CQ@i!#8#okQ@_!#8#4h!#8#3g!#8#%p!#8#<pQ>v!#7e+HQ>{O3S@q!#7e>!50-%@r!s<3mO3S@s!s90oO3S@!#N=+DQ@rQ@s!#7e%!#M{%!t<2@tQ@pQ@c!#7e~!#7e:f~!#7ZK!#7QK!#5=05Rp!#fa-1!{2$!$z2'2!sD$!#hs?1Fp!#7LQ5;p!#hs&fuOOfq!#5H%!+bv%m!#7Q'N!#7Q6!u5~!u5K!#7T5U!#7T|lp!%R%'!#S4%p!ux'Rp+051!#7T3!sS%!s'+!#I1%T!#7T4_!sE&!#7T1R!#7T%A!#7T0A!#7T:B!#7T$u!#7T%uQ!%^U/!#7T7!sY&vO2S@wO2S@x!%^z1!#7WOe!sy%2S@yO8Q!%_/B!v3$!%_/-Q@[O2S@z!#6d&!s4${Q1qQ@_O1S@|!sO&iQ@^O2S@}!sO$o!s4&~Q1r!sO%A0!#H6I!%_'1Q@w!#75ojQ@k!#X>%!%^N&!%^%&!#\m%3SA1!#6Q>B!#6Q$A2!s<3mO3SA3!s90oO3SA!18N'1DQA2QA3!#6Q%!#Mq%!t<2A4Q!%^?JO!#6Hafz!#6@B!#67K!#3{05Qp!%H-3!$vM+2!sD$!#g5?1Ep!#62Q5:p!#g5&ftOOfp!#4'%T!#67$l!#67'M!#676!u5~!u5Q!#6:2T!#6:|kp!%a8+!#R@$p!u{'Qp+050!#6:3!sS%!s'+!#GG%S!#6:4^!sE&!#6:1Q!#6:%@!#6:0@!#6::AO1O1SA5!#6:$A5Q>!9_D-!#6:7!4o}%SA6O2SA7Q>_!#67[d!sv%2SA8!#FhLd!#FhG!,OZ+5iQ@hO2SA9!#66&!s4$:Q1qQ@kO1SA;!sO&hQ@jO2SA<!sO$l!s4&=Q1r!sO&>!#6_I!,OY+5aQ1CQA6!#6_oiQ@y!#Fn4!,O[35!,O[%A?!#Fn;A?!sT$!#Wo+!,O[,SA@!#G0+[Q>nO3SAA!#7]>A!#7]%B!s<3mO3SAC!s90oO3SA!;Ly+DQABQAC!#7]%!#MU%!t<2A!t~$>!$U8~!$U8'fv!#7^9!#7UK!#5A05Pp!%D$3!$tm+2!sD$!#h2?1Dp!#5AQ59p!&;>+OOfo!#5F%!,9~%k!#7U'L!#7U6!u5~!u5S!#7U0S!#7U|jp!&'g'!#Qn%p!u{'Pp+04o!#7U3!sS%!s'+!#GH%R!#7U4]!sE&!#7U1P!#7U%?!#7U0?!#7U:@!#7U$E!#7U%EQ>!%=1+!#7U9!sY&FO2SAGO2SAH!&2w$!#7XXc!sy%2SAI!#7XLc!#7XGi!#7X+hQ@uO2SAJ!#7/&uO!#WB$y!#WB'gQ@x!#h=%e!s1%1r!sF$!#W<%AK!#7LCe!#7L+`Q1CQAG!#7LohQA8!#7L4e!#7L3d!#7L%!$0u<A!,:j15c!#7L-!3sX'!#]?%3SA!%WP?@!#7L%O!s<3mO3SAP!s90!st$!%WP-AOQA!%WP%!#MJ&!t<2AQQALQA@!#7L~fr!#7D0!#7;K!#5#05Op!%AG3!$r~+2!sD$!#gI?1Cp!#5#Q58!&v=&OOfn!#5%%!,LU%j!#78'K!#786!u2~!u2R!#75-R!#75|ip!&;q'!#Qn%p!ux'Op+04n!#753!sS%!s''!#HC&Q!#754\!sE&!#751O!#75%>!#750>!#75:?!#6Z$R!#75%RQ>`O!#75A!sY&SO2SATO2SAUQ>]!#75[b!sy%2SAV!#75Lb!#75Gh!#75+gQA!$@^&e!s1%1qQA8!#72'fQA7!sF&_!s1%1r!sF$!#GUId!#7/+_Q1CQA!%T5o5gQA!%gu45d!#7/3c!#7/%W!#7/<WQ>g!#6m+uQ>lO3SAX!#6m>?!#6m%Y!s<3mO3SAZ!s90oO3SA[O!#6m,YQAZ!#6m$!#N$&!t<2A[QAWQAM!#6mvfnQ:q!#6\M!#4K05Np!%>q3!$ps+2!sD$!#dE?1Bp!#4KNp+057!#fT$fqOOSA\fm!#4S%Q!#6_$i!#6_'J!#6_0A\!#4~'Q!#4~|h!#4L'n!#P5%p!vN'Np+04m!#4~2!&JA,np!#El+P!#4~4[!sE&!#4~1N!#4~%=!#4~0=!#4~:>!#4K$!8:[%A]Q>!;t}3!#4~2>!#Ud&^O2SA_!&V_1!#4{Oa!sv%2SA`O8Q!&VlB2p!&Vl1QAEO2SAa!#46&E!#4V%!%b+'5eQAH!#4V%`!s1%1r!sF$!#4VI!&VY1QA^!#4VofQA!9wA%!&U|'!&UW&!#Z8%3SAb!#3r>>!#3r%c!s<3mO3SAd!s90oO3SA!#[3+DQAcQAd!#3r%!#JB%!t<2AeQ!&UmJO!#3iAfjQ:q!#3XD!#3S05Mp!%9J3!$kr+2!sD$!#af?1Ap!#3SNp+056!#cu$fpOOSAffl!#3,%!,xA%h!#3X'I!#3X1!sQ0!#3Xzg!~~+m!#LA%p!vN'Mp+04l!#3X3!&c1+m!#B7,O!#3X4Z!sE&!#3X1M!#3X%<!#3X0<!#3X:=!#3X$!7,m%Ag!~~$!#3X@!sY&hO2SAiO2SAjQ>P!#3[[`!sy%2SA!$&'M`!#AXG!-EO+5eQARO2SAl!#3c&!%J;%AV!#4''dQA!%J;%>]!s1%1r!sF$!#4'I!-E?+5]Q1CQA!$%zpeQA`!#A[4!-EA35!-EA%A!+^[<A!+]B2!-EA,SAnO!#Au&!#Wd$3SAo!#5%>=!#5%%p!s<3mO3SAq!s90oO3SArO!#5%,pQAq!#5%%!#H6%!t<2ArQAmQ>!$&<gQ!&=|%:q!#4~;!#4y05Lp!%5d3!$hM+2!sD$!#_7?1@p!#4yNp+055!'0|&OOSAsfk!#4S%!-0o%g!#4~'H!#4~1!sQ:!#5'6!sD&!#50_f!#4Q'l!#JB%p!vX'Lp+04k!#503!&wc+!s'$!#BA%N!#504Y!sE&!#501L!#50%;!#500;!#50:!<Va$At!#50%tQ>!7\`-!#507<!#Ab&uO2SAv!&~@$!#5,X_!sv%2SAw!#5,L_!#5,Ge!#5,+dQA]!#4b+]!#5&%`!#5&'cQA_!sF&V!s1%1r!sF$!#_k&x!#5,Ca!#5,+\Q1CQAu!#5,odQAk!#5,4!5ow$SAy!#50-`!#50%z!#50<z!#501_!#50-{!#50+RQ>`O3SA|!#50><!#50%}!s<3mO3SA~!s90oO3SB0O!#50,}QA~!#50%!#HC%!t<2B0QAzQAn!#50^p+02GQ:F!#4u%?9Q?9!~D/!8{g$B!~G_ep!&Ye-2Gp!$t9&!%Us'4jO@SB2!~M2!&Z@+!&ZE'!sc%M!~P$SB3!~S0X!sK,O4SB!~Y1K!~Y&:!x7$B5!~\,:!~\2?6!~M%?6!}s$O2SB6!~P0?8O2Q>OO2SB7!~9PQ?5!~#M^O8O3SB8!~&>p!49{%5d!~,,cQAgO2SB9!}h'g!~0&k!~0+bQAj!~0&P!s1%1r!sF$!#@4:SB:!~0+!wJ+`!~3,[!vU$8!~3%SB;!~6dp!&e8%5cQAw!~95`!~9%B<!~9/_!~9%B!54K<B=Q>X!}w,]Q>]O3SB>!}w?;!}w%B?!s<3mO3SB@!s90!}w$!9$Q+DQB?QB!6Q>%!#F_&!t<2BAQB=QA{!}w?SBBO2SBCO2SBDO2SBEO2SBFO2SBGO2SBHO2SBIO2SBJO2SBKO2SBLO2SBMO2Q4c!~3%O2Q:FQB1QBMg04C?!#@S$FQB2QBLQ:F!}~&!}^F7!|e/5KQ=`O3SBN!s<$!+a_=!5b?%B!+a\&c!#3j$!+OL5l!+OL/2eO2SBO!sT+!+=x4l!+=x/!sV%P!+={-BOO!+=o:lO1O2SBQ!+=r+cO2SBRO2SB!8QY,f`Q2J!4^%,p!-@&%BTQ1@!v-0L!v-&U!v-8!9Lc%!uy&d!uy<mO1!6as$!ui:m!ui1f!+@c/f0O2SBV!uh:mO!+@Y/d!#57$W!ub,i3C1l!ts$CQ2J!3_#,!uk+XQ2vQ1AQ!u[:!vC/kO2SBY!ukL!sa/jO2SBZ!u{A!vC$!xV,ZO2SB[Q!uD/!u?&:FQ!za;BZ!zU2SB\!zX>BTO3SB]!zL@BXO3SB^!th-TO2SB_QBSO2SB`O2SBaO2SBbO2fW!tk$\QBbfS!s1$]QBafO!s1$^QB`fKfJO4!s$%QBPp+02YO6QBOp+02]O6O4!sQ$3QBKf_!s1$4QBJg04D[p!'#v&!&oQ0!~79p!$yD&ap!$Xs&^p!#bU&Xp!':M&^p+04]g04FE!y+,!t$$!1X\'!sm%^O2SBc!sw,O3Q!&cm%g04G`!tj:!teL]!tj'!te/p!#ho-4Pg04IKSBd!wO$!{t$2<QBXO2SBeQ53O2SBf!7M>1BeO1SBgQ!9Z?+Bh!7Kz&O2!7M@8BfQBh!7M@JBeQBg!7M@%BgO2!9]`-55!7M:4Q4jQB`Q1B!tl$_O1SBi!tz'QO1SBj!s1$RO1SB!||$lO2SBm!tx:_QBi!tK'iO2QBSQBl!u1LQQBj!sd'jO2QBRQBk!s7'kO2OBO<fJO4SBnQBm!7Tx/B[O1SBo!sv$!7DQ$Bp!7Td-Bo!7Td,Bq!7Td@BpQ!7T40BoO1SBr!7TdgBoQBr!uK'!%{,+!s=$!7TdC4ZO4SBsQBq!7Td<4k!#6r$t!7Td3Bu!zL3tO1SBv!7Td$Bw!y/'O2SBx!xP:uQBw!x?LtQBv!ua'v!7TdM4]O4SByQBx!7K]3:Q13QA!x4$zO1SB{!#G|%2CQ!s7%|O2SB}!7U8A50!vB%~O1SC0!si-~!ut$C1!t:'4p!&?A%C2O!9Mp,C2O1SC3!9NR8!#7{/56!sx%4!se04O1SC5!se%2!+V$154!tj$C6!sX06O1SC7!9O4$!&r:'YO2SC8!9OA-C8!7U>95[O2SC9!9eh74J6SC:!3si$!6;^05!/HA%Q8fO2SC;!7/L$!t9&;!s1+8hO2SC!7Wu&!6<Q85m!sq0=!6<2%!#F,/!9g=$4!uu$>Q!9g2'42!#Fc$1!5td$SC!5TU%SC!$2@%SCA!9fU%!9f}$42!9f}+!}3$OSCB!9fw/!sn%!%=8+!sI$!7R%1>p+03L!sQ$!s\%!s6$O2QCC!v~+p+03N!1{V$!uA1!vn2!&V/%!ut'E!vg0EO2Q!v\;!&g6%!s_'F!vU6f3Q5MO1SCGQ5Ef6!s3&HQC@!#4Q0XQ5OQ8OQ8PQ1!7SD&8UQ!7S\&1SCIO2SCJ!sG'VQ8WO3O3Q!7SZ0SCKQ!7S]5!s1&!s+%!7[6$f4!s<0!7T#$4O2SCLf4!sK'O4!s2/O4f3!s4/!7TM^Q8I!7[Z,N!7OW&;O1SC!&q~&CN!7TE3!t7W!7Tb&CNO3Q5gQ8[!7UDO!sf+8I!sf2O8!7UAH!s+$ci3D4__x4pB013DQ!xl0Bf1f!{0'Vf1f4O2!s6-!s2$f4!yo1!{~$!7UP/pB113Df0Q4z!#7Z'!#?D&!+F?$!#6e0!,/O$1fCfDO6!u+$Ti3E!9hK%7pB213Ei3F!s7&5!s7$Fp!7V:73Fi3G!sO&!sq$3G!sf'H!s=&8!s7$Hi3I!s7&9!s7$Ii3J5cstr!s]%Ji3K!s5$!t=%Kp!7W?Wi3L4HBD0!sj$!3|'$!'l<$\OGO7p!5xr%5Rp!,pg%24p+01oOHQ:FQB5QBIp+01kQB5eQ:F!#[q,BHp!20O$!s8'!sF$B6QBGp+035!s4$7QBF!:-H-Q?7O2Q2;Q1B!:-@55\!+Jd$!y;$2Q!#At$!#?+$!#<S4B{Q!#<,0C0Q!#;V+!su$dO2SCO!#:=/OO1!#:l+4p!&g1%CP!sK0P!sK'!#;x@!9\/$CQ!sb0Q!t//!#;u/5!#;u$R!sU0R!sU/!u'$hO2SCS!sK0S!sK%>Q!#;^%SCT!#79&9!#<5:]O2SCU!7jM6CVQC:Q!#:w%SC!#9`&C=!#8+=!#;b&o!#;b,!#805SCXQC>QCAQCBQ!#:E7!#9z$SCY!#:H+N!#:H4P!#:H5SCZ!u-$!#9P$SC[!u-'F!#:4@R!u#1SC\!s~3]QCGQ5EQ!#:%1!#954!#905!s6+Y!#8^0f2!#9-,1!s2,!#8v_5\!7mR09Q!9r6$O2SC^!#8np^O3Q!7g478J!#89P!#8$-!'@6$!#Jh&1V!#88$f2O3Q1B!#8%$!#7}@f0!+V_'3TO1!#3D064O2!s8-!#t9+!sP$O2O1p!0hF&LO5!t~$TpB213Ep!#7u?p!#7j,!s+$Hp!#7T%M5cstr!#7t$Mi3N!s5$!#8|$N!s+$Jp!#7`]!sb$L!#66&8O2g04JgSC_Q!#6F%O6QB7!#6t$8QBEQ2J!#jj'!&gu%12!#k[&XQ14Q1Y!s8$3f!:=C-9!#?V&!s+/N!yp$SC`O1SC!708$!s$0SCbO4!s|2p,2dwQAwO1SCc!t/4!s%-4e!sw7d!sw8p!sw&eQ!sG:h!sG&f!sG;b!sG&g!sG&UQ14O1SChO3SCiO3SCjO3SCk!=?}$!se4!vj$_O1QCbO4SCl!uk7!sI+dO4SCm!u=7!sI1n!u?7!sI1o!uA7!sI/QCh!=ME%3O3SCpO3i3O1gpB013O!xz,w!xz:!u@4f0!tH&qQ!v'&Cp!#aH%!su-p!suC!uu+CqQCj!tl%!sp8h!spMn!sy-i!ui'!s{8b!s{Vo!t+-!vq-!t-/4c!|S5!|w0!{u;!sF+!{D:!sFBh!sFBb!sF0!u4/O!v,%Q?5O1SCrf0!:J}$h!s7&sf!:K6%p!s7&tf5!s7%w!s7&uf9!s7%s!s7&vf=O6QB8!#3w$:QBD!#w5HB9!+h#'!$:M$!+h#'!s5&!#w3&!#7_'AhO2SC!}k$x!+gy,!sd'<!s5/!#wQ-!+gy+!th?Jp!$7h$!$'55fF!sY9Kp!$:`&Al!uC,?!uC1?!uC-d!uC-S!+j81!s^'<!s5/!u=3!tS6Lp!$I:&Aa!tS,@!tS1@!tS-eQB|!tF/@!tF1!s5$f2!tF/!vU?Np+05iQ!$gQ6f0!sP71pQAJ!tw,B!tw1B!tw-g!vL,@vO2SCyO1SCz!u2/B!u21!s5$f4!u2%Q:q!u+<Qp!%QB$!%Am3f5!s],!sT+Pp!%34&@zQ@{Q@|Q@}Q@~QA0f6!#~Q-f1Q2JQ3sp+03CQ3s!si=!ug$f!8=-$!sr%!u;$!s8%f6f2O8O4i3P1d!wI$P!#d]&!#J[2!'18$C{!#t|854!#D3$|QC!sM$}!#S6$2CQC{O1SC~!#dv%C|O1SD0QC3O2SD1O2SD!#l:9C{QC~!#dA%C~O2QC}QD1!#e#JC|QD0!sd&D0O2QC2QC!:Q^%!tK$OBO<fRO4QD2!8@7?!-cR%1SD!:Lu$!#jQ$D4!#jQ-D3!#jQ,D5!#jQ@D4!#iy1D3O1SD6!#jQgD3QD6!um'6!#Fg'!s=$!#jQDbO4QD5!#jN<53!xr$D!:N&22SD8!#jN1D7O1SD9!#jN$D:Q2!#jN'D;!x^9D8QD:!xMKD7QD9!u^'9!#jNNeO4QD;!#jK8@!zS$<!#RX-D<!#R}'!#jB=!=k>$D!:OM/D=!#U?26!t,$>!sK0>!#U?H!vY&?!sb0?!#U?;<!t^%@!sU0@!#Tr&!#TP'aO2SD!::N/D!8@K:5cO!::N7!#j'863O1!#RS'SDB!#fB-DB!#U<D65!sf-!#S;$DC!tH3!#U<?T!#h[1T!#U94V!#h[HV!u?-D!u?0D!#UM@XO!#WN=!#UG/8^Q8_f0!$F++!;7o%!&vm%6;!,%Q,!sB%p+03SO!88V,!#PQZp!#P3j!#3o$!tt+!8`B$A:!8[7'!s@+D!uR%3!#;i31pQ@lf0!#=8+!,<4$@mQ@n!#<g+!s;$f7f3!#;R'I!#`m/@\O2SDEQ2!:h5&!#=x$jQ!#=x+RO2SDF!|`%G!sF-f0O1!$51&2!:Ql$!se'i!|P$!#8J%H!$1,%3Q@]O2Q!#Rm$@\!7te$!#6n$HQ@}O3SDIeQDI!ux&DG!ul0Rp!%k;&@`!v<,F!#@30!s5$f0Q@a!ux,!s:%8f4!ux4DF!um,!#@G'!&7I$DJQ2!#cp0f!#WR%!ul3!#><8!#8H%KQ29QC4!#5%'5mO2SDLO2SDM!#>0'DKO1SDNQ1VQC5!s7$LO1SDOO2SDPO2SDQ!#8P9KQDN!#7{&NO2QDMQDP!#>0K4QC5!#=w&5O2QDLQDO!su'O!#>0%TO4QDQ!#>0+C7Q!#=l,R!#=l-C7!#=l-S!#=lAR!#=<1C7O1SDT!#=lgC7QDT!u@'T!#=l'!s=$!#=lDdO4QDS!#=l=!#g=$DU!#=l4V!#=l2UO1SDW!#=l%XQ!#=l,Y!xB:VQDX!#=lKUQDW!u^'W!#=lNgO4QDY!#=l8?lO2SDZ!#;R/ZO!#=lE:!v6%[!s`0[O!#jM2nO2SD\!sK0\O!#>926O2SD]!sK0]O!#>9GA!v~%^!sb0^O!#>9:?!u'%_!sU0_!u'36!sK$`!sK0`O!#>^2eO2SDa!#>^/a!#>^:g!#>^O7!#>^/b!#<E/b!#>^E9!#>^4c!#>^OX!#>^1X!#>^4Z!#>^HZ!u?-d!u?0d!#>^@\O!#>^R2!#h#3!,aP&!#hU0>O!7LA%!sK-p+03V!#>pkM!s+$!#h1r@S!#<=+R!#<=,!u@+!#>P%nO3SDeeQDe!#<I&!:bu$!#<I&Sp!&8c&@V!#<I+G!#<I0!,VT%V!#?c$!#>\+!v[$O2f0!#<`+!sQ$f9f5!#<`+f3Q@af0!#}A%wQ@m!s3/{!s3,!zq$Q@kO1p,6DX!,&;&!%rT&O6!u,,Op!%R$&A9QA:QA;QA<QA=QA>f5f1O8O4eO4O4i3Q2HQpB013Qi3R2q!#\b$Rf1f0O2n201100001!++-$!$1P'wi3S2q!,_z$S!sR=Q:FQB;QBCg04KFp+02GQ!$D+-p+05[!v7&;!yn$1fO7Q:qQ16QBBg04LlSDfg04MJSDgQ4@!sP&Q4A!#SO$hQ:F!$VKUQDhp!$Fq&bQ?5O>SDiQ1AQ>S!+du&6QDfQ!tB+=!tB&SDjO!'sC$!|p/SDk!$OV&6QDhQ2gO3SDlQ!+fe&!$uU%3SD!2;x/SDnQ!$VX1:!$VX$Do!s<3mO3SDp!s90oO3SD!:e>$Dr!so&DoQDpO2SDsQ1HQ!$h8%SDtQ!tH3uQDqQ!+g2&SDvO2SDwO2SDxO2SDyO2!#[Z+;Q3s!t,$!#bh1d!s%$!#bh'!#`7'1ZO2SDz!,56/e!w`&sQA!;3&/!s5&SD{!s8&p!s8+|!s8&h!s8+}!s8&b!s8+~!,58&f2!s|$4=!s2->!s2+!z`$!;I:Ap+02H!t|&c!t|,w!t|&QCcO1SE0!s1$eO1SE!s<%fO1SE2!s1$gO1SE3O6f0!;4^'!#G7%2!yh6<!{++!$]9$E4!$]d'Q4@f!u8$!7YC,!#g3%P!#un9!wdE!wW6f2O1QD{QD|QD}Q!vk,p!%2/'E5!,9$'!s8'6!,9''!s8'7!v}Wf0O1QE0QE1QE2QE3O6!v3%!;88'!$pD%2O2Q!v91!}E-!v<+SE!'eV&!#s3:!v?X!w,+!>?:$E9!vS+!vP,E5QE6Q!u{Yp!#w9,O1SE:!v7+!v4G!ui6p!uib!uX$!vZ+!ul&;!ul+!uid!uX$p!#y\,O1SE<!ul+!uiWh!uie!uX$!v]+!ul&=!ul+!uid!uX$p!#|#,O1SE>!ul+!uiTb!uih!uX$!v`+!84@$!ui%!uff!uU$p!#~G,!t'%0!,Ch%!ucE:F!uNBI!#tL'!,Gs3!;Ei-5!;Ei25!;Ei25!;Ei25!;Ei2!s7%!#5t-!#wc$!#5q'!s5&!%4i/!vX;SE?!v[3G!u-&!;^,-5^!u-3^!u-3^!u-3^!u-3!#II$!w7$;O5SE@!w:-!9$I$EAO2SEB!#@I+!#:&$C!#6o2<!#6o3DQ:FQE?QEAfB!s1$!t'2!26X$6O4O4QEC!$rU&!#;M%!{_$1!>XN&6f1!#Ai$E!;87&EFQ2h!sT,1!sT&SE!9pn%SEHQEG!sc&2!sc$!s?%g04MgSEIf0O1f!87f$0!s#$!#Eg$000i3T1b!y{$TQ16QEFpB113Tf0QDjf1!#=A+j!s|$!#Va&!u1+g!#Fl$SEJ!sF%!vF'f2f1O3SEKO1SE!6j:%SEM!sF,1f0O3SENO1!sq,2f!wJ$O!ut&P!s]'QQEP!s`,3f2O3SER!wB'g04NH!tU'S!u\9!z+$!;HX%!u:&EMpB1!s;$1120f0!xH&?!xH$f1O3!xb3?!xb+f0i3U3Hb'pB213!#OA$w!s21013U!%/~$EBQEDO2eQ!$'/$Q!$&}$Q!$&s$Q!$&i$Q!$&_$p,2dxQ?5!#L?1^!yY%2O6QDieQ:FQDkQDy!#Hk&!y`$EFQEHQEE!y;,!#B$&!vC%Q!xr&0!v<;!xm&H!xm,!#Bx&>!#Ib&ET!xm,EMQEQQEL!x',3!+X8$!z9+QES!t<=!wR3Q!wR>p!'T>%40f2O1!8}k&212wO!;7B$wi3V3Hbt!u=$Vi3W2Hf!s2$W!vJ$nQDxQ!#KD%!}+5!{<%!}+&!vN,SE!#Kr$6f0!}O-!}3'!z^%!5:O%QEV!$|<'g04Ni!|{=!w/-U!w/+ET!$A-'6QET!t=&!|v1E!9g8$QE!++:%SEWQEN!sC'O!~l&!%Ww%QEXQER!t_+OK!|'%!|$>!;Oc%!wT'W!wN$!xy$22!wT+@!|$,!{}/!s=%O3p+034f0Q!%Z|&Q!8N$85eO!#IB+!sD$!%2d$!7u~15cO!/^@/f4QALg04OkSEY!s~8f!s~-SEZ!t%>!7w%/SE[p+044f0O1O3i3X2Hc!wm$X!y5$AMg04PESE\QEZQE[Q2J!s}+!sj&!s6,!t@8!%;f$!t='i3Y3in!#6o$YQ4c!ss3O2SE]!ts$f0O6!$9Z%!tY$!x'-2!s-$11!#Lv%!#42=X!#48$!{n$rQDwp+02m!#SR&6p!%G%$FO3Q>R!wv;!8%C/B<O2p+05VQ>TQ!wO:`!wO0^QAyp+03n!w#'Z2H!uu%Z!w#$B<QE\Q!sM$!9Qd&!s@%!uf50000!%&o$DuQDvQDsQDtp+02nf1Q38!#tW+Ai!$VF%H!$VF6^!$VF-f0QCw!#^W%Ah!#[{$HQCx!sX0]!#]N&i3[3Hlt!w,$[!#Bz%[i3\3Hok!s3$\QDqQ>T!w,$f1!un+!#rY/BYO2SE_!%#a9!7iE$E`!#iV'5eO2SEaO2SEbO!#rf&E_O1SEc!#mR%E`O1SEd!s1$aO1SE!sY$fO2SEg!#mR8E_QEc!#l}%EcO2QEbQEf!#mcJE`QEd!sd'dO2QEaQEe!s7'e!#rn%LO4QEg!$1x?4lO!$1x$E!$y6$!#s2$Ei!#s2-Eh!#s2,Ej!#s2@Ei!#rZ1EhO1SEk!#s2gEhQE!$wp&Ek!#7Y%3!s=%!#s2D\O4QEj!$uH=mO2O2SEl!#s23Em!#s21ElO1SEn!#s2$E!$x~$!#s2$Ep!x^:mQEo!xMLlQEn!u^'n!#s2N_O4QEp!#s22CyO!#os&Cz!#rzD2!u~%qO!#pP,EqO!#pu%DL!s>+DO!#rCF8!v7%r!su0rO!#rC:6!tL%s!sU0s!sU$CTQCVQCWQ!$]_=CYQCZQC[Q!$\#0!;DYqQ5aQ63!$Zn-a!$YmG!;D4+Q1|!#IT$HQ!;Sx$!#>m$!$YL,`f!;D;$!$/P&4O2SEtQ1SO2QEtp+05nO!9Hh,!$/L~!$/LF!#?|%!#>08^!#<q-!sK%!uR+!8s]$!>}n4!+Zs,!s@$B!#Sg%!88N%!9Lh$!#7F%!sD,eQ>!/H3$5!0Xi'!#TP%!&T<$hQ1pp!$FU$^Q1qp+05!;ng$5fQ>_Q1r!s8-`p!%Py%4!=f9$p!&eW&hQ1uf!$ah$!<ot5!&fD,jp!&Fi&ff!s`$5O;Q!>ro:|!y,$}!t7&:!8G`$Q1!5oD'56!>ra0!+t|%!#D|%12112!#<C$!>rK2!tX$Q1JO4Q!>r?'!#wX$!7Lk+f6O2SE!92F'5hQEu!u3$O3O2!5s8,!$/T$!8}C,5iO!8}C15iO1O1f7Q>t!sc$3sQ!8O/'0!v>$O!8O/+p!3Hr'!8O5756!5pL$5!7a>%!$Gr%EvQ!%O/$!$R%$[p!'X?8!&me6!&,T6!+\TT!&]?Q!7xY$5:!8O5356QEvp!u9:!u&,!tZU7!44%-!'Xh$!7r+$!'GO$mO!3l$%5!7r%$57!$$}+!?-[$3z!#Av$HQ!9H{%5lO!7wv$5:Q1!7wv7p+03!7bi;!tZ'!'}`$!2EI$!'l'$oO3SEwp+03!7c2-Ew!to&j!3mq&3!7c5'!{L$?!s+$!8NV$!#G&%!9pG2f:!4YF$!{G$!75z$5n!9i/0!%,#$f;Q?o!#M#$H!sm6<!sm%SO2!8Oh1f!4X`$60!{60Lp+03KO4f5!#W$$!+rE0f!2{j'!u'$1VQ?X!#}`+!+Zo%!sQ&!/Q+$!#Pt$7Zp!+o>$Q7Zf!:[o%!#Om,P!#Ij%!#Je964!#O]DfBO!8KW;p!$qc%1SEx!tk&CO!9lB1!#xr/PQ2!9l#'!s6&!9l%7!t%-!#t'$I!$1=+!tQ5S!tQ%!>]8&DO2SEz!tT3!tA'QQ2!8In966!v+0HQ1CQEt!t=&!v76F!#Qh0!%R$/!tD'BQ3zf<!ts$Q3}!s0$67!x-%!8Ip&Ey!$1k:6O!$1k1O2!$/}5S!sJ4!sD%!8Ir/66O1QEz!tM%3Q8j!ta%21QEzQE!9<9$67!-+6-!6J_15!6o8%=p+03TQ3}!s0$6!6o;1p!&$q$O2QE!+%S-f!/%G,i3]4HnilpB113]i3^2ZC!s2$^pB112!8`|$f!s+$g!s+$i!s+$k!s+$o!s+$p!s+$ri3_2B!sD$3_i3`2DW!s2$`i3a2Hn!s2$!$t3$s!s+$!;o^$Li3b3HCR!sE$bi3c2BS!s2$ci3d3HIP!s3$di3e2HB!s2$ei3f2H!#_i$fi3g3Hov!s3$gi3h4Hinb!s4$!#mZ$!#@O'!#V9-|!#@X5!#WN+!#@^7eQE|!#7@$d!#@W-dQ>]!#@n'!#@W0!&+_'p+05fQE|!#@W%!80f$5eQ>`!#@W%!s8&!+o8$!#@W03!sk&u!te+!#@]:!&oM+ip!&Oq&!,HQ'p+054!#@cK9!#@c45!#@c]iQE|!#@c9E|!#@Y'gQE|!u/$!#@Y22!#@Y2h!#@Y3!-L3$!x/'>n!#@_8j!#@_1Fp+03E!#@_85!#@_%!8$/%!%N>%E}Q!#@_-!#@Z~!#@Zbp+05:!#@_%9!#@_45QE}p!u9:!u&,!tZU6!#@_/!va$!:`b$!'P6$l!#@_'g!zS%6QC8!#@U,G!#@U'k!#@U&9!#@U=H!#@UC!xg$!/1Q$!#B=$nO3SE~p+03!8%k-E~!te&i!#@U'I!#@UR!}X+4SF0O2SF1QE|!#@Z6lO1O1SF!8z>'Q?1!#;#&F1!#@N'F!#BT$!zp0Kp+03J!#@A,!+w,&E|!#@:1=!#@:+!%@M%!t[%!#@3-N!#@3:O!#@3A3!#@39F!,-+-F!#@%5Q!up%4!tZ$!#?z;O!#?z1O!#?z?Q!#?z'?!&VX+Ex!t16!#@r,!#?W:5!#?W4!#@x'!#Mi$F3!#?<@R!#?<'6!#?<1xQDCO2QC\!#>O95O1!#5Y$66!#>O'RQ21QE|QE!9kq$66!#>O>A!#>O,S!#>O'7!#>O4=!u@&QE]pB013!s+%^!{I$e!s+$f!s+$g!s+$i!s+$!<%T$o!s+$p!s+$r!s\$_!s+$`!s+$!%3u$!8=H$!#=s%!s>$!#i?$!#mF$!$qZ$!t4$3!#t,$!%&M$!|\$!#<y'!#=J'X!#{K'O!#V}6!sG&!#|4$F5!#=R9i!st&F!~-%!%=w$!sE,hQ>!#3$%i!#=Z26p!$t9%p!#TK$!tc-3f!vv%!#=k$!#4}%iQ>o!#=k%!s8&cp!&Qx%!#=k,7!s|&u!sq&4f3O!#WN<!'pA+!#6A$!t6%!s`%5f!9n7$58!#=sK=!#=s49!#=s]m!v306f5!z`$!#Wi=!sP&7f!{2$SF6!#>@'kQF!w6$l!#>@26!#>@2l!#>@$F2!ss&8f7O3!#6E$!#>65n!#>61J!#8,$!#>679!#>6%8!#>6%!%E6$F7!#>6/!%fs+!+TK5!#>J~!#>JJ!#>6%=!#>649QF!z<$!u97!u&,!tZU:!#>6-!+fy$!8;6$61p+060!#>6'!8;3$5:QCU!#>6,K!#>6'o!#>6&=!#>6=L!#>6C!#UF$!tP%!#Q^%3SF8!#;V$!#>6+F!8@{%5m!#>6'M!#>6T!zB$;f:O3SF9!#Wr+QF9!#Ws76!%$Y$!s]%<f;O3Q?B!#W};!sN&=f<!8Au&!#X/4!sJ&>f=O!,xx$63!{X0Op+03N!#>v+!#ky$?!;|`%!,D+&!sl&?f!6vi%!#?7-F4!#?7+Q!#XK-!s[&@f!:e`$!#?H0R!#?H:S!#?HA7!#XUD!tG&CfB!8?{$!#X_<U!w5%!t|-DfC!t|%!#?j;S!#?j1S!#?j?U!#Xf45O!#Xf5V!#A6$:!t[0EfD!#5`$;!#@?:T!#@?<9!#@?=7!tQ+!v\<GfF!v\1SF<!#@n@V!#@n':!#@n0F:QDc!#X^$!$y\%!#@v99O1QF;!sh%!#@v&!sk$F;QF:!}i%:!#@v>E!#@v,W!#@v';!#@v4!&-~$F<Q38!uz>HfG!uz%!#?9&0!#<%&g04P_SF=Q2Wn10113C0002!s%$!s#$i3i1!#@X$ig04Q<SF!;`e'f0O6QF=g04Q!4Wo-!tA&IfHO!#W7+3f!$,v%!$,d%!#Bm~!#BmK!s+$Y!sb$I!$_Q%!uy&10!#>S%I13Cp!#9--!/S2,?p!,qj&]p+!472-np!1rg/:p!6&X41p!5MP4Sf0O!#us$!v<%Vi3j3Hb!u/%j!&#z&!s$5QBJe!sD=!s$7Q?:!%_L$7!y^'!5Nf$G!#9c$;!&9/'O2SF?!53N$p!$`d%4jQ?;O4SF@!{,$2<Q:FQF?QF@p!8Zg&3!t4%i3k2P!4Sx$ki3l2P!%>=$l!$c\'!$1>$101!$1L$0!$d0'm2P!$1u$m!sREn2P!$0L$n!sREo2P!$e0$o!sR?213>i3p3DS!sS%pi3q3D!s`&q!s`'1!t4<r3D!0i9%r!sS+1!t5;s3HBD!sS$si3t3HCF!s3$t!uCEu3HC!{S%u!sSC!s+$_!syEv3HTP!sy$v!sS+1!sy=3<!sL?!$B,$w4Hfr'!sT$wi3x5Henv!s5%x!wJEy4KEEP!s4$yp+01Z!$kx$!uI+z!tN7!$jk-!s+${!sLCi3z2u!4[o$!sxDi3{2u!{;%!s~F|2u!{[%|!sRE}2u!{[%}!sRE~2b!4]}$~!sRD402b!uR$40!sRE12b!uR$41!sRE22b!uR$42!sRE32b!uR$43!sRE42b!~/$44!sRE52b!|x$45!sRE62u!s~%6!sRE72u!s~%7!sRE82u!s2$48!sR=i492DO!sL$9i4:2DR!s2$:!sX+!}I;4;2EV!sR$;!sRE<4PRES!sT$!}P@!sT%=3ST!}@$4=i4>2WM!s2$>!t5E?3MI!s_%?!sSE@4AR!t5&@!sTC!u&EA2H!vX%A!sRC!s+$?!x+C!s+$J!sLHyO8O6Q:FQ;8Q;If9!s1$=Q;HQ2JQ13!#vM9!%S}$!%%:/FAQ1!#V3'1Q!72f$:|Q1Vf0!sf'!#Dx'3@O1!72l-SFBO2O2SFCO2Q1VQ;0Q1Vp,3phiQ;1O1!sg1!s9%!72_,SF!/oy%Q2x!#Od%I!u6=Q;<O1SFE!u71!u4;!ux;@!ux3Q!u:%O2SFF!u:+f0Q!tj:3sf[Q3s!tB&!sY-Q8i!ue+f0!75>0!sn03P!%#h$!vF%!w\&!u=&FCQ:!'&;&Ip+02;QFAp,3PHI!sO$p+!?&M$FGO!:c@$VQ;:!tW$A!ws5?O1!7#M0O2Q;9O!%Q20;3O1SFH!$E|,FI!$E|-FH!$E|,FJ!$E|@FIQ!$EL0FHO1SFK!$E|gFHQFK!$CD%F!,pg+!s=$!$E|C2;O4QFJ!$E|<!:>F$SFL!$E|3FM!$E|1FLO1SFN!$E|$FO!$E|,FP!$E|8FMQFO!$E|JFLQF!%?y&FN!$E|M2>O4QFP!%:086CQ3rf!$iW$2SF!%}U/F!%}U+!$F=2;[O2SF!%}T/F!%}T'!<c53;cO2SF!%}]/F!%}]';f!%7|-;f!%7|93:O2SFT!%8#L!,C|$!%5f&FU!%5f-FU!%8#D!,if&!sf&V!%5p6!$G0/!tT0fi!sb-W!tJ0W!tJ=fk!s\-X!#70%Y!tC1g04R7SFZ!s^0j!s^-[!t<%!#WK'8hQ1CO!~-$\!|''X!sd'hQFYO2Q24Q!t>+]!#Z-+g04RXSF^!sC%Q4cQ5Lg04S?O2SF!$'X$!&>F$eSF!0PP&!u[%]!#Z@$F]!#W#&F>g04SeSFa!u/0l!u/-!%<j$SFceQFcQ!uX1!w\+Q!w\0!%;+%!uO+!sX7R!sX0e!up,8bQFe!#Xo'4!s3'SFf!ux,QF^!s>%Q!uW2!+4i%Ff!uW,Q!uR1!tO+S!#<L4geQFgQFZQ<!%@9$!wt,25!wt+!$oh$3Q<!uN'25Q8bQ<3!{k&Q24!s3'SFi!u&1!s>$Q!wj+25!wj$j!u90!,XN%Fi!sv'!u9%<:!sy&keQFkQFZfr!%@0$!#^5+3!tr$SFlO1SF!&}L$3fs!tt&43Q8bfs!%@A%Q24!s2&SFn!tr0!s=$QF_QC?eSFo!ti0n!ti&n!sl'!ti$!5oY%SFpeQFpf0Q2WQ5Gf?f0f!+7W&>SFqQ5GQ5JpB1!s5$rf@!&AS$Fs!:nd0!s%/!&A\/g04UISFt!|K$!&Am3!s%2CIO1SFuO1SFvO1SFwO1SFxO1SFyO1SFz!xh%Q!sf$S!so&FyO2SF{O3O3SF|!t2&!t>&V!sJ'xO2SF}O3QF}O3SF~O3!sO/g04V2SG0!u4$MO2SG1!sh&F|!&CH'!s~/!u>-FzO2QF{O3SG2Q!t#3Q!so+G2!so7!tA&L!:je<!s%~!s%E8!/JU$!s$~!s$&2SG!wQ-[!s-%W!&B]$:g04We!w7$R!vL':!xw$1:!s9'CO2O4O3O2Q8V!w'5!w}+W!wg$O!s?7!wc%!s$/Q!:u^@!s+%!&6j%2!&7-=7!&I+%7O2O4f7!&6{,7!&7=/!&7r7!sp86!sp?f7!&8\9!sb%5!sb'!sD$CL!tS1O!&JNFX!&8mdN!&2;,!:se$G4O1SG!%gE%SG6!&8''!s}?G6Q5]Q!=5G%cQ1cO3SG7!&In&7SG8!&9jC!s=8g04XF!u\UG7Q8\Q5\!tO'6SG9!:zJI!&Mw'NQG!-oI%Q8\!&;<$g04XjSG:!t1&!&NK-!vO'O3QG6O3SG;!:z|,!upB!x5\!&<h,!&PIJC`O2SG<!w`+!&>I_!sy&aO2SG=!xo$d!&?HfG=Q8\Q!ts+!sra<!tfm!==`%!#5L'!=<X-!ytI!yQ%!&Rz%g04YMSG>!x5,O8!s$/!&AvLpB013Di4B4__x!#az$Bi4C4__x!#b\$Ci4D4__x7!s4$!&SS1!s%+!#@5%f6O2Q1Hf6!#@3'lQF!?}x%SG!'{#$3f6!#AM'f7O2f8!#A:,!so+3O2Q1Bf3f!+2m%Hf6!$5z%!si$7f6O3Q1Hf7!s<&B!v{'f6O2g04Z4SG@Q2?f7f8!t2%!#y24!s+>!&UF7pB114B!s+$C!s+$Df0Q24fy!#D;$8b!s0&fy!;Lp73\O4O2Q;|Q<Lp,1Cf5f6ftp!+0J&kp+03Tp,2C1O>!wu$!;+r$!;+`$Ui4E2zhpB214EQ!uQ$p,1CQ<CO2!s'$ei4F3H10!sH$Fi4G2H9!s2$Gi4H2H8!s2$Hi4I2H7!s2$Ii4J2H6!s2$Ji4K2H5!s2$Ki4L2H4!s2$Li4M2H3!s2$Mi4N2H2!s2$!%\J$=i4O2H!t@%Op!#xs%!$ljB!;6]U!ud,:}O2!s'%!$yJ>!#WH$O1SGA!#ZL,GB!#ZL-GA!#ZL,GC!#ZL@G!sY$!s=-GAO1SGD!#ZLgGAQGD!#Wl%G!;Is+!s=$!#ZLD<O4QGC!#ZL2;NO2SGE!#Z@3GF!#Z@1GEO1SGG!#Z@$GH!#Z@,GI!#Z@8GFQGH!#Z@JGEQGG!uR'G!#Z@N?O4QGI!#Z@>!:Sg%SGJ!#Y<-G!0fG$!$yW@2RO2O2SGK!s`0KO!#ZL;gO2SGL!sT0LO!#ZL&m!#ZL/m!#ZL1;n!#Z?M!-1L%!#TG$GM!#Xs-GM!#Z?EM!sf-!#Z<E!#Xg&!#Pq%[!t02!#V}%!sj1f2!#PJ$G!;FE<Q!;Et-!#;\?_Q8\Q!;=/+!s/'5_O3!;=:'!#:jF!tV'E!|m$Q21!;<n$1f!'7L$3!#7x-f0Q;]!$4f$f!&qB%!sw$!#6l-!#4pr!~1%:yQ21Q:[!s+&:y!tk%!#4z5;M!#4n$O!#4n-P!#4n/O!#4n-Q!#4nAP!#4n2OO1SGR!#4nhOQGR!~B'R!#4n+OQGR!#4nD=O4QGQ!#4n3QO2SGS!#4n4T!#4n2SO1SGU!#4n%V!#4n-W!#4n9TQGV!#4nKSQGU!uR'U!#4nN@O4QGW!#4n8;aO2SGX!#3U/X!#4e;;dO2SGY!sT0Y!#4Y;!#;L,U!#5;$!%|J/G!%|J%>Q!#g_%!~Z'T!#4e2p!#4e9!#fu%!s^'V!#4DEN!#4DQX!t00X!#gC=m!s~@!#d^9P!t]3!#d[+FdQ!#d:/d!#d:-!s3%SG[!#d:1d!#d:4G[O2Q1HQG[!#d:0!#d~&G\eQG\!to2fo!te;!sK/p!#8o,]!t|0G]!t|-!s3&SG^!t|1!s>$!t|3!-Oj%G^!t|1!tE/q!tj1SG_eQG_QFZ!#dK&Q!#es+;!s`&!#es%;!#es-!s3%SG`!#es1;Q25Q!#ed0G!=/B%G`!#ed1<!sj&aeQGaQFZ!#d3%Q!#eN'u!tO&!#eN$u!#eN,!s2%SGb!#eN0uQ43Q!#eG0Gb!tL&b!#eG0v!sh&ceQGc!#eG$FqQFrQ!#d{>!s%5!'#k0!#bp-F}!#dK3vO2SGdO3O3SGe!s;'uO2SGf!#^e2eQCJ!s:5!;U>$!s:2W!#d?>wO2QGdO3SGgQ!t45g!t46g!t4%!s4,!#_sX!s+$!#]}$8O2!'%V/!#`/>=!sZ&=O2O4f=!s\-6!sP::O2!#^j$!#`CE!sZ'<!t+$9!t+-5!s2-3!u@<;O2!tb0=!#aw:!#`HD!#^MZQ!#]]Q9Q1!'0?%\Q!#]$N!#WjD8I!t2&G4O2SGhO3QG>QGh!#Y^f!#Dq$5_!#_s/1!'fk&Gi!',,$!#\k%MO2SGj!#[qgiQ5g!&u5%!#FD%!s>%h!tW';O2SGkO!v}+OO2SGlO!#Zv'[!s[$cO2SGm!u<'!sP%eO2SGn!s4'<O2SGo!|`&!#\-N8!v>18!wW18[O!u&+k!s=&GmQGn!}r,!sW2!u\%[QGh!sE/l!sb-!tt'!w9$!w-+!#];\pB014B!s+$C!s+$Di4P4__x8!s4$Pi4Q4__x9!s4$Qi4R5__x10!s5$Ri4S!s5$!$=u$Si4T!s5$!$>X$Ti4U!s5$!$@;$UQ1!#7lI!#]D&!<i@$f<!#8y&!#^%'!#;Q&43f=O2f>!#9m,!#]5$!#^A$!AE{$Q21f!sN%!'>Q$f>!sd$1Q1Vf9!sN$:O!;<[,8f;O!$VG,!sQ$f5!t?%f6!sz%Vf8!sW%!93g,!sG&Q21f7f:!s9&f;!sN&!1OU'f=!#^rE!#^fI!s+$P!s+$Q!s+$R!s+$!sb$4T!s+$Uf0Q<NQ8b!6JA%Q3zp+01If|Q3!?Hb$p!5C7$O3f{Q4IQ8jf|Q21Q<!/&l%f|!#nB$!;]T$3aO!$:z2!sG$!#B>-Gp!$7k-`O1Q<5!sa9!sK/!sk2<5!88\$!89H+kO2f5f6fOfQfkOB!{;$!#`Y/p!#`S$!wz'!sb/gO!89Y-;{!s5%!t[:\!t[4!sI&j!sI/Q;{p+03]!$\e-V!8:c,;{!v^&x!#5|&q!tD7fx!t::fxQGq!t03!8;#&bO2O2ei4V3H11!un$V!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$Mp!#bO,p!#bI+!#TQqp!#cK13bQFE!%pR-!8=a%GrO6!$BV&<O1!$>p$Q;<!$@@,!&3p,pB013PfVQFEQGrO6O2!sd'p!$>u%FGO6Q;=eQ:FQ;>Q;Gf5!s1$?Q;Ff1!s1$DQ;!'&[$@Q;AQ1@Q28QBVQ;!&n'%3CQ!'Y1$;BQ;C!#3O%CQ;BO1SGsQ1VQGs!>-$$Gt!'Xi:;BQGs!#RF&sO2SGuQ;CQGt!#S/J!sg%Gu!><8&tOB!'Xb$!{K%GsQ!#Wo,v!#Wo'Gt!#Wg%w!#WgAvQ!#Wg1sO1SGx!#WghsQGx!us'!8,^'!s=%!#WgD:O4QGw!#Wg2:zO2SGy!#Wg4z!#Wg2yO1SG{!#Wg%|Q!#Wg,}!#Wg9zQG|!#WgKyQG{!uR'{!#WgN=O4QG}!#eW>!4W5%SG~!#V`/~O!#Wp;XO2SH0!sT/H0O!#WpE!#f,$H1!s`0!#5R$5>Q;b!#eW/b!#Wp2m!#eWMI!#eW-H2!#W/-H2!#W/1!#ev%!$@OLh!t%-3!t%03!#eP2[!t%7!#eI+!%a;=!#eFA!#E}'5_Q5\!#e;I!tB$Bf!$Nn%1C!th&!>5^$2!#q75!3ny$1O!>4Y$!#e0}O4Q;@f=O6!#5w/!8\i,f0p+!8\h+!#6-$g04ZP!sH'Ap+03D!sn+!$jK,;!$j}$!sZ$^i4W2Z!$Z0$W!$XLDX2ZP!sR$X!sREY2ZF!sR$Y!sREZ2ZL!sR$Z!$XV<O4i4[2Z!$[V$[i4\3HP!$Z#$\!s['1!$gV>E!$XeGxO:!;DYJ9!<ZP%2Q!:_2%O:!$rY$!$r_4h!s+$!$re$j!s+$!$rk$l!s+$!A4r$n!s+$!$r}-q!s+$r!s+$!$rq'0!/X$&d!vu-12:!uF&3P12If0fkfYfUf=f<fIfEfDfCfBf;f@f:f>f2O@!y|$!$sg$:!;GAU!<Df1O!%Hl2!;_V$p+02MQ8uO3!$pi$PO2Q!/YrL2Qf1O2Q9JO4Q!;GS&!uc&!x,$!;GM0\!/co+!:tc~Dp!:Np4=p!:-z&!x}%p!;2|Mbp!+P7&cp+01`!/fC$2N!t=&Z!/vm~!/vm22\!#Gm&AQ!0V?02!+`~+EQ!/fWN2^O!0C8E2!+2^+2c!/fT22^!0V?5!ANA&21Q9!0mNU2!+2[+2[!/fDs!u:$!+2S22`!+Km22!+2P%H!4Ku<H!4J\12^!%/Z4f3Q9HO3SH5!sj4!/f-09BO2Q!sL22p!t25!+>o,!sR/!#Lq&!vr&!+=-3!}Q&!/f$of4!:tW<!8X@$!+K[$cQ!;|ZN^!%/'$AQ!#Q_51^!#PU/!zC+QO2SH!%@E'2SQH!x1$T!#P%$!}H+!wV%!}H0Q!:tND8qf0O2SH7!t-$f1QH!zc$ZO!;|P~!u~/!8uu4!sC,!;|P<^O2SH8O!9/]4H8!:tD%X!s'$O!yB0!wf$!:tA8H9p+01XO:e!<6VPOp!#9_%p+02P!<6V&\Q!sv,pB212!s++!#=9&!$~-+!%$^:!sX$!?]:$g!s+$i!s+$o!s+$!>TA$f!sD-h!sJ-!#EK$!#=}/!$rBGn!tb?!sL+o!sLHp!sLHq!tf?!u|+ri4]2B!up$4]!s>$!&#E$`!s+$ai4^3HB!#Cw$^i4_2DI!s2$_i4`3_H!#c4$`!#D8B!w\2!$vVA!sF5i4a3HZ'!ts$a!u,$si4b3HA!wr$4bi4c3HKX!t[$!%5c%!#EsDd2E!#e4$!sRFe2E!ua%e!sREf2HU!sR$f!y/G3e!sLCi4g2HZ!sx$g!sxH!tF>i4h2HA!vS$hQ2TQ!AkOBQ2PO7p,4GRET!s5&2O6g04\<!sbAfvftQ2OfwO9p,5GDEFL!s9,4!#LH$4hi4i3HL!#Km$i!u2$bi4j4HFR!$}|$ji4k5HCEI!#Jd$ki4l4CAL!s4%li4m4ART!w_%mi4n3MST!s3$ni4o3F!%$X%oi4p3HF!sM%pi4q3Ha!}p$4qi4r3Hlo!s3$!%<c$ci4s3PRE!s9$si4t2H!s2%ti4u2cf!s2$ui4v3PM!z$$4vi4w2Σ!s2$wi4x2!sv&xi4y1s!s1$yi4z1!sT%!AVL$Hi4{2f!s8%{i4|1!|o%|!sC$!s+%}!s+$~!tc$0i4}3s!#lz%}i4~3s!#m>%~i502s9pB0150i512s8!s2$1i522s7!s2$2i532s!w8$53i542s5!s2$4i552s4!s2$5i562s3!s2$6i572s2!s2$!6h3%!s+$!#`L$!%1r$!#Pt$!%2~$!#Q\$!sP%Bi582s!sV$58i592s!tv$5!tp$3!tj$3!s2%:i5:2tp!sD$:i5;2g!s2%;i5<2s!s2%<i5=2ra!s2$=i5>3DJN!s3$>i5?4HOM!wa$5?i5@3OW!sA%@i5A2DJ!s2$A!t8$!%A<%i5B2H!|/$5B!s8$Zi5C3Hf!xy$5Ci5D2Kx!s2$!%:F$@!s+$Ai5E1!s\%!t;$!%A~$3!y}$3Pi5F5flush!sG$Fi5G2n!xl$5Gi5H2n!{:$5Hi5I1S!s1$Ii5J1!zU$5Jg04]\eo").
Qed.

(* ------------------------------------------------------------------------- *)
(* ------------------------------------------------------------------------- *)

(** gd_params at the instance: deflateParams_core on the same call stream with no input (GzDP.DP_Bridge's
    [gd_params_of]). *)
Definition gd_params_ofA (d : DS) (ao level strategy : Z) : DS * list Z * Z :=
  let x0 := DeflateState.set_strm (dx d) (call_strmA (ds_strm (dx d)) [] ao) in
  let '(x1, rc) := deflateParams_core x0 level strategy in
  (sdx d x1, rev (cs_out_rev (ds_strm x1)), rc).

Variable KP : Z.
Hypothesis GPARAMS : forall d ao level strategy, gd_params gops d ao level strategy = gd_params_ofA d ao level strategy.
Hypothesis DPARAMS_CPS : deflateParams_cpsA RT.
Hypothesis CPCP : cpc_of CDeflateParams = ZA_DEFLATEPARAMS.
Hypothesis STKP : ZA_DPARAMS_STACK <= cstack_of CDeflateParams.
Hypothesis FKP : (ZA_FRAMES <= cfk_of CDeflateParams)%nat.
Hypothesis KP3 : 3 <= KP.
Hypothesis C_EQ1 : C = 1.
(** the model's facts at deflateParams (GzDP.DP_Bridge's DP_PATH / DP_DINV / DP_STRM / DP_LIVE, at the ASan path) *)
Hypothesis DP_PATHA : forall x level strategy ao, dinv x -> in_int level -> in_int strategy -> 0 <= ao < 2 ^ 31 ->
  dparams_pathA4 [] level strategy
    (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)) level strategy)
    (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)).
Hypothesis DP_DINV : forall x level strategy ao, dinv x -> in_int level -> in_int strategy -> 0 <= ao < 2 ^ 31 ->
  dinv (fst (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)) level strategy)).
Hypothesis DP_STRM : forall x level strategy ao, dinv x -> in_int level -> in_int strategy -> 0 <= ao < 2 ^ 31 ->
  cs_next_in (ds_strm (fst (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)) level strategy))) = 0
  /\ cs_avail_in (ds_strm (fst (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)) level strategy))) = 0
  /\ (length (cs_out_rev (ds_strm (fst (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao))
                                                           level strategy)))) <= Z.to_nat ao)%nat
  /\ cs_avail_out (ds_strm (fst (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)) level strategy)))
     = ao - Z.of_nat (length (cs_out_rev (ds_strm (fst (deflateParams_core
                                                          (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao))
                                                          level strategy)))))
  /\ - 2 ^ 31 <= snd (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)) level strategy) < 2 ^ 31.
Hypothesis DP_LIVE : forall x level strategy ao, dinv x -> in_int level -> in_int strategy -> 0 <= ao < 2 ^ 31 ->
  ds_status x <> FINISH_STATE ->
  ds_status (fst (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)) level strategy))
  <> FINISH_STATE.
(** IO at deflateParams: no input, but DEFL_CPS's dio_sep still asks the stale next_in to lie below lo or at or
    above sp (io_low). *)
Hypothesis IOP : forall (Σ : rts RT) c s m O sp tp lo S ni no d (w : list Z),
  env_A gaddr env cl_live cl_frames RT Σ c s m O sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo <= bv_unsigned sp - cstack_of CDeflateParams -> 0 <= zlen w < 2 ^ 31 ->
  owned_in gaddr O ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of gaddr (dblocksI d)) ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of gaddr (dblocksI d)) no (zlen w) ->
  dlay_below (dl_io (dlayI S d) ni no) lo (bv_unsigned sp)
  /\ dio_sep haI (dl_io (dlayI S d) ni no) 0 (Z.of_nat (length (gz_bytes w))) lo (bv_unsigned sp)
  /\ (gz_bytes w = [] \/ in_chunk (rt_live RT Σ) no (Z.of_nat (length (gz_bytes w)))).

Theorem gA_dparams_cspecA : dparams_cspecA gops gaddr (fun b => zrdI b) d_tinA d_toutA dblocksI env frame cl_live
  cl_frames RT nstep cpc_of cstack_of cfk_of C phi KP.
Proof.
  unfold dparams_cspecA, call_contract_Ar.
  intros O S ni no level strategy d b w p1 p2 Kx Hlv Hst Hni Hw DJ OWN HOME DJN.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ PMc cf
    HE PRE BS Hlo Hal HF0 FDO MST ART0 CALL HCEIL HFRM HCR HLV HA.
  rewrite GPARAMS, GRET. rewrite CPCP in HA.
  destruct PRE as (HH & HZ & HU & E0 & E1 & E2 & HKX).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof HE as (_ & HTP & _).
  destruct (IOP Σ c s m O sp tp lo S ni no d w HE ART0 CALL Hlo Hw OWN DJN) as (BEL & SEP & OC).
  assert (DENV : denvA RT Σ m (dl_io (dlayI S d) ni no) (bv_unsigned sp) lo).
  { apply (ENV_DENV Σ c s m O sp tp lo S ni no d b w HE ART0 CALL OWN HOME HZ); [lia| exact Hal| exact HCEIL]. }
  pose proof HZ as HZ'. unfold zrdA, zrdfA_of, zrdA_of in HZ'. cbv zeta in HZ'. destruct HZ' as ((PR & DSTd & DI) & HBF).
  assert (Hwl : Z.of_nat (length (gz_bytes w)) = zlen w) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  pose proof (DP_PATHA (dx d) level strategy (zlen w) DI Hlv Hst Hw) as DP.
  pose proof (DP_DINV (dx d) level strategy (zlen w) DI Hlv Hst Hw) as DI1.
  destruct (DP_STRM (dx d) level strategy (zlen w) DI Hlv Hst Hw) as (NI1 & NA1 & OL1 & AO1 & RC1).
  pose proof (DP_LIVE (dx d) level strategy (zlen w) DI Hlv Hst Hw) as XLIVE.
  assert (Hdrep : DREP haI bsegs m (dl_io (dlayI S d) ni no)
                    (DeflateState.set_strm (dx d) (call_strmA (ds_strm (dx d)) [] (zlen w))))
    by exact (drep_call m S ni no (zlen w) p1 p2 (gaddr (ds d)) (gaddr (dw d)) (gaddr (dp d)) (gaddr (dh d)) (gaddr (db d))
                (dx d) [] ltac:(unfold d_tinA, d_toutA in HH; exact HH) PR DSTd).
  assert (Hdin : din bsegs m (dl_io (dlayI S d) ni no) []).
  { pose proof Hni as (Hni0 & Hni1).
    unfold din. cbn in Hni0, Hni1 |- *.
    split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia. }
  set (x0 := DeflateState.set_strm (dx d) (call_strmA (ds_strm (dx d)) [] (zlen w))) in *.
  assert (A0 : cs_avail_in (ds_strm x0) = 0) by reflexivity.
  destruct (DFLD (dx d) DI) as (SE & LA & SN & MA).
  destruct (params_credit x0 (fst (deflateParams_core x0 level strategy)) (dparams_forced x0 level strategy)
              (dparams_forced_01 x0 level strategy) A0 NA1) as [CR1 CR2].
  rewrite WcA_set in CR1, CR2.
  assert (Hlvw : a1 = wz level) by (rewrite E1; exact (KitB.gzw_wz level)).
  assert (Hstw : a2 = wz strategy) by (rewrite E2; exact (KitB.gzw_wz strategy)).
  unfold gd_params_ofA. fold x0.
  destruct (deflateParams_core x0 level strategy) as [x1 rc] eqn:Ecore. cbn [fst snd] in *.
  eapply implMA_ret_cps with (P' := dpostA RT Σ (pin PMc (cfg_model cf)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
      (slow_W (dl_io (dlayI S d) ni no) (gz_bytes w) lo (bv_unsigned sp)) (za_wpost x0 x1 (dparams_forced x0 level strategy)) m
      (fun v m' => v = wz (rc mod 2^64) /\ DREP haI bsegs m' (dl_io (dlayI S d) ni no) x1
                   /\ dout bsegs m' (dl_io (dlayI S d) ni no) (gz_bytes w) (ds_strm x1))).
  - eapply cps_conseq; [| intros c0 E; subst c0; exact HAp| intros c' H; exact H].
    pose proof (DPARAMS_CPS Σ (pin PMc (cfg_model cf)) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                  s9 s10 s11 t3 t4 t5 t6 F (Fcsr0.mkFc fc HF0) m (dl_io (dlayI S d) ni no) x0 level strategy [] (gz_bytes w) lo)
      as K.
    rewrite Ecore in K. cbn [fst snd] in K. apply K.
    + exact (pin_fdfs_only PMc _ FDO).
    + exact (pin_mat_stable PMc _ MST).
    + exact E0.
    + exact Hlvw.
    + exact Hstw.
    + exact HTP.
    + exact Hdrep.
    + exact Hdin.
    + exact (dout_call m (dlayI S d) ni no w (dx d) [] (zlen w) HU).
    + exact DENV.
    + lia.
    + unfold ZA_DPARAMS_COSTG. rewrite C_EQ1 in HCR. rewrite PHI in HCR by phi_ok. lia.
    + exact BEL.
    + exact SEP.
    + left; reflexivity.
    + exact OC.
    + exact SE.
    + exact LA.
    + rewrite A0. lia.
    + exact SN.
    + exact MA.
    + exact DP.
    + (* io_in: no input pending at deflateParams *)
      intros HA0. exfalso. exact (HA0 A0).
    + unfold gz_bytes. rewrite length_map. unfold zlen in OL1. rewrite Nat2Z.id in OL1. exact OL1.
  - intros c' (Σ' & HP' & ZS).
    split; [exact (proj2 (asta_unpin RT Σ' PMc (cfg_model cf) _ c' HP'))|].
    destruct ZS as (ZL & ZF & ZP & ZV & ZC).
    exists Σ'. split.
    + eapply asta_true. eapply asta_mono; [exact HP'|].
      intros ms (v & m' & HR & (ART' & MI' & WM & ST') & PRES & (EV & DR & DO)).
      destruct HR as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & ->).
      assert (KEEP : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       outside (fp_of gaddr O) (bv_unsigned a) -> m' a = m a).
      { intros a H1 _ Ho. exact (PRES a H1 (w_client Σ m O sp lo S ni no d w ART0 CALL OWN a H1 Ho)). }
      destruct (LAW_KEEP Σ Σ c s m O sp tp lo s m m' O sp HE ART0 (Z.le_refl _) HE ART0 KEEP WM MI' ST')
        as [Henv' Hfr'].
      pose proof HE as (_ & HTP' & HLV0 & HCL & HCF & HBD).
      destruct (drep_back m' S ni no _ _ _ _ _ x1 DR) as (DH1 & DP1 & DS1).
      destruct (PTR_SDX d x1) as (P1 & P2 & P3 & P4 & P5).
      split; [| exact (conj ART' (conj MI' ST'))].
      unfold gz_post. exists u0, u1, u2, v, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', (Fcsr0.fcv fc'), m'.
      split; [reflexivity|]. split; [exact (Fcsr0.fc_ok fc')|].
      split; [split; [exact Henv'| rewrite ZL, ZF; exact (conj HTP' (conj HLV0 (conj HCL (conj HCF HBD))))]|].
      split; [exact Hfr'|].
      split; [exact (kx_keep Σ c s m m' O sp tp lo S ni no d w Kx HE ART0 CALL (de_mi _ _ _ _ _ _ (ENV_DENV Σ c s m O sp tp lo S ni no d b w HE ART0 CALL OWN HOME HZ ltac:(lia) Hal HCEIL)) MI' DJ HKX WM PRES)|].
      cbv beta iota.
      split; [unfold gzw; exact EV|]. split; [unfold in_int; exact RC1|].
      split; [unfold zlen in *; rewrite length_rev; rewrite Nat2Z.id in OL1; lia|].
      split; [unfold dblocksA; rewrite P1, P2, P3, P4, P5; reflexivity|].
      split.
      { destruct DH1 as (q1 & q2 & HQ). exists q1, q2. unfold d_tinA, d_toutA. rewrite DX_SDX.
        rewrite NI1, NA1, Z.add_0_r in HQ. rewrite AO1 in HQ.
        replace (no + zlen (rev (cs_out_rev (ds_strm x1)))) with (no + Z.of_nat (length (cs_out_rev (ds_strm x1))))
          by (unfold zlen; rewrite length_rev; reflexivity).
        replace (zlen w - zlen (rev (cs_out_rev (ds_strm x1)))) with (zlen w - Z.of_nat (length (cs_out_rev (ds_strm x1))))
          by (unfold zlen; rewrite length_rev; reflexivity).
        exact HQ. }
      split; [exact (dout_back m' _ ni no w (ds_strm x1) DO)|].
      exists (negb (ds_status x1 =? FINISH_STATE)).
      split.
      { unfold zrdA, zrdfA_of, zrdA_of. rewrite DX_SDX, P1, P2, P3, P4, P5. cbv zeta.
        split; [split; [exact DP1| split; [exact DS1| exact DI1]]|].
        intros Hb'. apply negb_true_iff in Hb'. apply Z.eqb_neq in Hb'. exact Hb'. }
      { intros Hbt. apply negb_true_iff. apply Z.eqb_neq. exact (XLIVE (HBF Hbt)). }
    + cbv beta iota. split; [exact ZF|]. split.
      { rewrite C_EQ1. rewrite !PHI by phi_ok. rewrite DX_SDX. rewrite C_EQ1 in HCR. rewrite PHI in HCR by phi_ok. lia. }
      split; [exact ZP|]. split; [exact ZV|]. split; [rewrite ZL; lia|].
      rewrite ZL. exact (live_keep_refl _ _ _).
Qed.

End DeflA.
