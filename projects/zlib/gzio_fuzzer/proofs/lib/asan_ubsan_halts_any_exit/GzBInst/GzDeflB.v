(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Arr FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA Zg_defl_ifaceA Z_fwA Z_deflateA Zlib_iface ZA_env Z_defl_iface L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Malloc Require MallocRep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB ArtKeep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzDeflCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAB Require Import DAB_Zrd DAB_Stmt4 DAB_Q2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAA Require Import DAA_ParModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAB Require Import DAB_ParStmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzZrdB GzFqB.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_GzDeflB () := KReplay.lz_vm "#%ARI47Corelib4Init9Datatypes4list00!sF=prod00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit6GzInst4GzSt4gptr!tA,7Numbers7BinNums1Z!t_?bool00I45stdpp9bitvector;definitions2bv00K!t/=N02!sD=8positive!sKI3!ty25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!tm>Z01!w7e2Gz6GzDefs7Z_BLOCK!tw82or!w44!s@&eq!vc/!wN8!tvp8Z_FINISH!vU>t!t?o4zlen!t;<3pow!wk@!y5H1K!}1A1!tN=add!udh;GzContracts8disj_all!teB2K!~pA!xgi5GzRel;ZSTREAM_PUB!ugkDeflCalls9dstate_fp!#4rp5gaddr!sze7GzBInst6GzZrdB8dblocksA!v#t8owned_in!x$n<!x$'SIZE!s~n5fp_of!swe4GzBW<!u{-B5dhome!t$e3Lib5Frame=disjoint_fromC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!#;&;6option!#<ef1B8RT_iface3rtsI!tm:?!s<25State5Model00!s\K3Run6config!u2g3GzB<!#4j,B5env_A!x'i4Step8rw_cells!szi6ImageA5bsegs!{un7zs_headC:!#3tj7!{z%B5DeflA6d_tinA!t,{7d_toutA!#6's4zrd!x}j3Mem8bytes_at!x%n8gz_!s}$!tujArr5u8arrC!#G#?7Z_to_bv!#9<j!}:+3gzw!#7>v9in_place!#;?t6kx_off!#6l+5Lists7ListDef6Forall!#6kgA6Shadow3acc!#7bo9rng_class!#D]<sub!y'A;bv_unsignedK!y/s9gz_callee02!tr<6modulo!{ri2FP4frm!#;kp9fdfs_only!tsi5RzCPS:mat_stable!t|p3ART!swp7call_ok!s{qrt_ceil!#Pt2Peano2le00C!s@13Nat3addC!#AW;length!#Aw;3nat!#Atq9rt_fram!#7pf!s}-:FRAMES_MAX!~8=mul!#=2z4psiA!vGtcredit!~e=of_n!#<Uf!y{2liveK!y&@1!tBp8LIVE!x%$!s|o4ASTA!#HAJ>Riscv!sE+=machine_state!{ir8entry_stC!#[u68eq_ind_r!zi{>gd_deflate_of!#C~fGzA6ImplMA6i!s,$I!#8BhNodes4node!#Luw4obsF!s~e!#Ez$Ops4gre!}Cf4Spec5Monad1M!#b09x!#bJ94Tru!vKh!#?|17gz_post!t#t6in_in!#blplpu!|i93not!#e_A2!tXpZ_OK!swo<Z_!#[o%END!t#o;Z_BUF_ERROR!#=-prt_after_fC!#71X6ms_mem!tdp6rt_sp0!sztvsh!#4Vu9live_keep!#3co4mre!|696!#9y$!v=g<Z_defl!x{&ZA_DEFLATE!vEi5WalkB8asta_p!#ehf!s{,3pinC!#`>M9cfg_mode!#E9{:!vg$entry!u_o=pin_!#Nln!t$+>pin_!#NpoZ<D!#@G$State8set_str!~zf!w83:call!t&$A!u,t7ds!t$$I!t#s=!#C\&!#F3lP9Z!#DZ&5dl_io!{C{5dlayI!v1fP6Z_drep4dlay!#Deg!#V|'3cp!#Qkg6ZA_env6dpos!#fLf!#6d16slow_W!s~g>Zg!t#-A8za_wpo!#L#3!#P',f!#DRf1Z7!{>&<!{9'core!uHv@!s2$forced!t2j6Malloc9!s,%Rep2wz!vN=s!#<UgA7ZG!{\%DREP!vFg7Z_dimgA3haI!topdout!swo=zs_priv!#t-j5GzDAB7DAB_Zrd8dlayA!#|2g!#7S16cs_msg!s~t<cs_data_typ!#<aucs_adler!x1o3DST!txt9ds_status!w%u!$5t$_STATEK!#TO8q01C!#p793mapC4!#`a%!sA%4List:!#ec$_ma!#I^e1Z6ZIface7z!s}%!#=Oz9dcall_wfA!uJ+9micromega;ZifyClasses7rew_iff!sMB5mkrel!#^X8iff_refl!siB6mkapp2!sLB3inj!sI68Zify!u]$Inj_Z_Z!t~Eapp!#ey24Znat5Nat2Z6inj_le!sH+5!sG$8PeanoNa!#kj+!sh=7inj_!$9{g1B:Zlib!#h/%ZA_!#jT$!tJ>9is_nonneg!u~69SatDivModCZ_mod!sP&!sW'!#i,:>pow_pos!sNC:pow!sJ&!#n`;:comparison!$Cm=7!sL%eI!u:5:ZM!xE,!s\$!vx$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!$Hr<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!$Ay=!v>$!t[F7!si<!$8q&2!t}I3!x9<8B!v;&C!zb@CZ!sT$Checker_sound!sXA=!sX0C!zv<4f!#[9hZ;!#;r&afe8!#8l&!t#e!#9u26!t%$A!#;qm8zc_inputK!szm5ZCal!$N^g!#?k1;zstrm_of_cs!}SF3!vFn<zc_avail_!#IBg!#H@$9DAB_Stmt4<defl_pathgA4!vVt=c!vV+all!t,t:cs_next!$IVg!xa3cs!w>&!t'v:cs_out_rev!#GWt!u/+ou!$$\<3opp!ydk6DAB_Q29slow_walk!#4-t;call!$'$%!#>j?3!sD@!#9t6!#?z:!#9[D5Psatz06!sOK4!#;B=3Pol!$Y,-!$Yp53!t6K2!$+}@2!u{N!#=EE3!#<{H!spF!#4-f!#\b27za_wpre!{o=div!znu3Wc!$Ipm5GzFqB3fqx!$Kt{WcA_set!t-|fqx!t-$!xs'!#T9,3!#5\g!#op,!$/=$_ret_!#gkg!$@a,cps_conseq!zjg4RetF7ret_st!$/Be!$4d-!#~H&!s|p:rt_pres!$b6g!#R}/7za_same!#[#73and!#[$-!sA-5proj2!yTo:asta_unpin!#\\9x!#E7f!t?,9!t?$true!s|umon!$K>i3Mem7mem_inv!|`jFrame5w!trm!sx%3stk!$:qiFcsr05fcsr0!#u3j6MState2MS!ujpmkR!tnp6ret_pcC!vfn3fc!yPf6Common8PropExec7seg_ro!$3xp7aclie!$;/f!wi,7outside!#<Pz8w_!u'&!#_~;le!#fO$!#3mg!$B{0TP_A!#=r62In!s=74inc!tVf!v$39drep_bac!$Tyf!#Ou4tota!#Ouw<!t'+!#U:g!$C<15kee!#A=k!#5i&_ok!#DZ{kx!$<-i!$++'5de_mi!}1|ENV_DENV!#n|A;!#qK%_rev!#lOBdiv!#lO1!|U6!#ts&!#Ggg!|[5out!|[%!#fQ;negb!#Mp<eqb!u++4Bool!s'$=negb_true_iff!#4\<eqb_neq!sh6>!sh$fals!siA6eqb_eq!#CM8or!%,|3!s@,2!$Nn75False!%2=3!$O3-!#E|89!s_$_ind!ue=div_mo!sG==mod_pos_boundK!#qYF2!~Ri9LiaTuning9zify_done!#W1J5!sOK7!#e,E7!#VAD5!#W3H4!w,<2ge!#;fu>!$J3'!#<pi!$Wm':!$[f+!#55zC!$7}'specA_inst".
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

(** The machine statement, and the path premise at a call (DPATH: ' coming conversion of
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
(* gzio: phi's equation at the states the
   contract reaches (dinv), so a floored phi (Z.max 0 ..) meets it and the gz proofs' 0 <= phi. *)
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
  ltac2:(KReplay.run1z_chk (kr_t_GzDeflB ()) [] "#B8Ep%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp'2p'3p'4p'5g0000S10g000PS11g0010S12g002CS13O2S14O1S15Q13!s%+p,2DSg002aS16Q10Q13O1!s--g003AS17g003dS18g004BS19Q!s%$g004gS1:O1O1S1;O1S1<!s2%=O1S1>Q1>!sr$1!t;%O2S1?O1S1@g005LS1Ag005gS1Bg006CS1Cf7O2Q1Bf7g006aO2O2g0085S1Dg008OS1EQ16f6g008iS1FO3Q1EQ13f8g009IS1GO3O2Q!s~$:^S1HQ1Cg00;:S1IQ13f5O2S1JO2Q1HQ1Jg00<KS1Kg00<hS1L!uJ$!uB&MQ1Lg00=FS1NQ!s%,!sD&OO1S1PO1S1QO1S1RO2S1SO2!t#&!t9$7O2S1TQ1SO2Q1D!tu$!vs%!tz$=kS1U!s5$O3!sE$Bg00>KS1Vf=!sg&8O2O2S1Wf<!v1$Q1Vf<Q1TO2f=O2!v8&>hg00@BS1XQ1?g00@bS1Y!w2%f?Q1Vf?g00ABS1ZO2O4Q!sM$Q!sH+=Q1WO4g00BYQ12!xx'D4S1[g00EHS1\!s;$!sC%dsp,2dwp,2dpp,2dhp,2dbO7S1]f?f;O6O3O!w$$g00FbQ12Q1[fA!tB3@Q1Vf@g00H<S1^!td7>Q1Vf>!u{&9!ua$4g00ITS1_!s|%Q!tfFf<O8O3!s$$4g00Je!uX'!sf$]fBfAf=O7g00L?!tP3!w2$BQ!tm'!tDO>!tD%f@!u6&;O2O3Q17Q18Q!|C'Q1<O1S1`O1S1aO1S1bO1S1cO1S1dQ!s%|g00MY!tU$N!{N/eO1Q1dO2S1f!tu'a!s@%g!s[%NEQ!~'%hpB1000S1ip,2Clp,2StQ13g00NgS1jp,2RTO1g00P8S1kp-0!sV%g00PnS1lg00QcS1m!s^&2!sk$Q1[p,3envp,7cl_livep,9cl_frames!sz$f2f5f4f6flfVfTf3O@!~>%S<S1ng00TPS1of7flg00UcS1pfk!wC&f!zJ$W6S1qfhO1fj!s>&e!s>$XUS1r!s>$dfcO8O4!s}%Z5S1s!xW'!tn$2dx!x_<p,4dinvfgf7flfhO>!sk%[KS1tQ!te$kg00\^S1uffO1!t3'^2S1v!sF%jQ1ufe!sA&Q1EQ1dfOg00_BS1wQ1cfl!yY%!sB'Ng00_hS1xfi!#3C$Ag00a=S1y!{H2mfWflfkfhfff7O;g00b[S1z!}O&mfWfbO5!#3P$!s$'g00d3S1{!{t$?!#7]'p-0f0Q1HQ1Cf0O2S1|!tD%dTS1}Q1of<f2f1!|v$ecS1~!w}%8!s;%O2!xv%i201xi211Bi221nn2001120000120121122i233patpB0123!}K3l!x'&g!}K%UQ1?O1S20O3O3Q1Bf6g00g:S21g00gWS22Q1cfYO2p,9cstack_ofg00hAS23O1!#7R$E!z~%i^S24Q!sX%ZO2Q1LQ!}T$25O2Q1CO3g00j>S26f<!{G$kLf7!s/$lcf8!s/$n:S27!um%:f>!sW$oK!s6%;f?f_f<O5Q1B!t2&`O2g010`!sG%<!w@%125S28g012OS29g012fS2:!wJ%g013FS2;O2S2<g013eS2=!sd%=O2O2p,6cfk_ofQ!uR%g015<S2>!#9/&g016TS2?p,1C!ve&qO2S2@!sQ$71S2AfsQ2@ftO3!s9$8NS2B!t/%>!vI%!sm&9eS2CQ2:Q1?g01:ES2D!sM%?!yX$1Q2Cg01;ZS2E!tW&<9S2F!s0$=OS2G!sT%@f?Q1Eg01>aS2Hg01?hS2Ifefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEp,6cpc!v#'fDOSO2f>O5g01A>S2J!vm$1Q11!|7&3O2S2K!#=0&O2S2L!s;&Mg01A\S2Nfvft!vR&sO2S2OfwO4S2PQ!sI$CCS2QQ1og01DWS2Rp,5nstepg01EjS2S!#5D$!sQ$GBS2Tg01HRS2U!s>$O1!}i'p,2ISp,4gopsQ2Mf0O7fDQ2M!#6'%lg01IaS2VQ!#6f'!s0/AQ!vv'0Q1kg01J;S2WpB0000Q2H!}c$1JWS2XQ1o!#6~1!#76U1O9S2Yp,5!s;$Q2Mflfkfjfi!x-$!wv7JfIfKfHQ20fvQ2Mp+01C!tm'!uZ'iQ1dQ11Q!wH$p-0f3!s4$!wc+p-0f!x$/!s6&!#5m&6Q1xf4O1O3S2Z!uh%L0S2[f4!v@%1A!{&$!#4o$2\Q1Bf0!xE%p+01EO2S2]!{P%!sO%!x_$2O2S2^!sM,D!sH+EQ15!#>OG1O8S2_!sQGp+01GO8!#8:$2VQ!#Gd$!s/+1nQ1of9p+01MQ1pQ1Vp+01Lf2O2Q21!tr,GO2S2`!s=$1qf3O1!sP&K!uJ&4O2S2a!s[2FO2S2bQ!s>$1rf3O1f1f0O8O4i243p2'pB0124O2i253p1!s5%5!v&&!#:g$p+01IQ1ug01MHS2c!vN$Q1Cf2O3O1O4!u@$6!s%$AQ!#<PU0f8!ug'!#<S$1NYS2d!#7k$!tK&GO!uf$EQ16p+01HQ1FO3S2e!s9%f2!s6&f!#:0$!s+%!x='6f0g0!~a$gO3S2hQ1DQ!s`&!z?&+01GQ!#I+'!#96&f3!ve,HO2S2iO3S2j!t14!#Iy$3f5g01ORS2kO3S2l!s>1PcS2mO3S2n!s;-R<S2oO3S2pO!zN$q!su&2lQ2nO2S2rQ1HQ2aQ2bO2Q!tH22p!u;5H!u;,S2s!sU/!#>H+i262b!xU%6O!#>b/O2i272p0i282d'i294used!#=e%700!#=b$8129i2:1pi2;4outb!sG&:!sG'712;i2<1ri2=2rc!sE&<!sE':12=i2>3a0!tS%>i2?2m!s2%?!#3A$!s2$<f4f3f0ORg01STS2t!#4Q%!#<X%kO2fHfKg01TlS2uf0O1O6O2i2@3ms!st%@f1O5!xs'0Q2<O1S2vQ!#<N&0O2S2w!s5+F!#Bk'BQ1VQ21Q!#;n&!|Q$x!s;$!#<V-yO2S2yO2Q2Af{Q2yf|O3!#3L$!#5A%!yY&!#5A-Q13!#5A/!s6&!t$+!}p/@O2!tr%z!t2%1Q2zp+01CO3O2i2A2y1!vz&A!#BI&!wb%B1yi2C2y2!sE&B!sE'A12Ci2D2y0!w[0012B12DO2!uh+!tE${!#5g+3g01UjS2|!sE-}Q!s5'F!#FE->g01W>S2~!sQ,30Q!s5'!sQ+28!#?Q$Q!#?L&!sO$1O2S32Q29!sC2FO2S33O2Q2EO!#B1$XRS34!#N|%33Q3!{e$A!s'$O!{=0i2E3Σ!y#%EO2i2F3cf!s5%Fi2G2!yB&G!z2%S35f@O:!s3$:Q2JQ!#=f%Q2MO2S36g01YoS37!s;'Q2PO3Q36Q2QQ1oQ!#>d+Q!#>_+f0fDQ!s~%i2H1m!t'$Hg01[AS38Q13!#@i0Q13!#>3'Bf!vs$2HQ2Ifgff!#A}a0fFOSO2f@O5i2I1z!tX$If0g01[]S39p,3CPCO6!tN+Af@!tN,!tLcFQ39fE!tO$?!}N&nQ1ofFf{Q1pfz!|e&uO2S3:Q1qfwO1fy!s<&t!#:]$wO1fsfr!#O:%!#9cVvfFf{fwO>!sf$t!tO%zQ1ufu!#Nh'v!s<%yQ1uft!#N~0^Q!#Ny${!#Ny0]Q1xfx!#Nt%Q!#No3|fff{fzfwfufFO;Q!#Nj'|fffq!#Nj0!ya?Q!z8/NfxfvQ3:fyO4O3fE!#E',Q!#D~HQ!#Dy0Q!#Dt5!#D<0m!#D>%ffe!xi8KfJfLfIQ20fw!#D<%D!#D<k2Z!s+$!#C~-!#Ct&2bO!#Cg+2^Q2]!#CS-!#C'LH!#C'GN!#C'+M!#C'&2i!#Bv4LQ!#Bl&2`!#B_6!#BX&!#BQ9JQ1uQ!#BL$E!#BLtM!#BL%Q!#BG-J!#BG3I!#B7$3;Q!#B:4!#B$$3;Q2s!#Ai6IO2S3<O3S3=!s`4q!s+$!#@m'`O2Q!sL22pQ3;!#@m1I!#@m+!#@j8!#@d8!#@P6!#@C6!#@86!#@1$!#@'<Q!#?~2lO2fIfLQ!#?y+!#?r32vQ!#?^,G!#?^;GO2!#?[3zO2S3>!#>O$|Q3>f}!#?[pA!#?[%3?!#?[&3?!}}$O3!vg+!#?U/!#?J6!#?D:!#?8-Q!#?#,G!#?#/Q!#>n,G!#>n,!#>W6GO2S3@!#>W'Q!#>R+@!#>R%B!s'$!#>R0!#>K&!#>D$!#>>-fAO:f!~K'Hf}Q1pf|!wA&w!~>%yO1f{!s9&v!~2%yO1fuft!#:4]yfIf~fz!#:4-If}Q1ufx!#:40If|Q1ufw!#:40a!#:4%~!#:40`Q1xf{!#:4:p+01@fif~f}fzfxfI!#:7,!sB't!#::1!uTYzfJ!sw%{!uW/Jf~Q1ufy!uW1J!um3!u@$b!uW%!sl$!uZ1aQ1xf|!uZ?Afj!tL%~f{fyfJ!u]2Afjfu!u]/!#<oM|fzQ2yf}O4O3fI!#<o~!#<o%qfpfofnfjfi!#Bb7OfNfPfMQ20f{!#<o%H!#<o~!#<o&!#3F'JO2S3AO!#<|/3<!#<|XL!#<|GR!#<|+Q!#Y%3LO2!#=-4PQ!#Xt3KO2S3B!#=;UN!#=;+I!#=;tQ!#=;6N!#=;3M!#=;%C!#=;<C!#<91L!#X=@MO2S3DO3S3E!#=RA3BO2Q!sL22p!t?5M!#=R~!#=RipO2fMfP!#=RLK!#=R;K!#=R5~O2S3FO2Q2!#Q_$Q3Fp+01B!#=Xg2]!#=N$G!#=N'Gp+01H!#=N~K!#=N;K!#=NA!|~$H!#=N6H!#=N%!v9$F!#=NKEO:f0!|xW|fL!wK$f}!#::-M!s:$Q1uf|!#:=0!s?$AQ1uf{!#:@0e!#:@+C!#:@0dQ1xp+01@!#:C>Dfm!sa$!tZ%~f|fM!#:F1Dfmfx!#:F/!t|+N!sa$Q1uf}!t|1N!u=6!tb$f!t|,D!t|1e!t|&A!t|?Efn!sa$!u%+@f}fN!u#2Efnfy!u#,!#<EL!tM$f~!|D&}O2!u<$O4O3fM!#<R~!#<R%uftfsfrfnfm!#X>7SfRfTfQQ20!up$!#<U%L!#<U~!#<U3NO2S3IO!#<U0D!#<UXP!#<UGV!#<U+U!#<U3P!#<U6T!#<U4OO2S3J!#<UUR!#<U+M!#<UtU!#<U6R!#<U3Q!#<U%K!#<U<K!#;<1P!#<U@QO2S3LO3S3M!#<UBJO2Q!sL22p!t?5Q!#<U~!#<UitO2fQfT!#<ULO!#<U;O!#<U4p!#7$$S3N!#<X'EQ3Np+01F!#<Xg3<!#<X$O!#<X'Op+01L!#<X~O!#<X;O!#<XA!}%$P!#<X6P!#<X%J!s'$!#<XKI!#<X$tQ1ofP!v|%1up!#:~%!#9r,Q!sB9EQ1dfi!#9u+!#UR/dfh!#9u%D!#9u>Hfq!sa$p!#>f&Cp+01AfQ!#9x1Hfqf|!#9x,!tj+R!s`$!tj&A!tj1j!tj,H!tj1i!tj&E!tj?Ifr!sa$!to+Dp+01BfR!tj2Ifrf}!tj'!#;bPE!ui$!{T,B!#;h$FO4O3fQ!#;h~!#;h%yfxfwfvfrfqfh!#nV5WfVfXfU!#;h%D!#;h%P!#;h~!#;h3RO2S3QO!#;h0L!#;hXT!#;hGZ!#;h+Y!#;h3T!#;h6X!#;h4SO2S3R!#;hUV!#;h+Q!#;htY!#;h6V!#;h3U!#;h%S!#;h<S!#:O1T!#;h@UO2S3TO3S3U!#;hBRO2Q!sL22p!t?5U!#;h~!#;hixO2fUfX!#;hLS!#;h;S!#;h/2`!#;['IQ2`p+01J!#;[hD!#;[$V!#;['!#Ya$!#;[~S!#;[;S!#;[A!|t$W!#;[6W!#;[%N!s'$!#;[KM!#;[$!}E$Tp!$0X$up+01C!#9S0m!#9S+!#SC/dfl!#9S%H!#9S>Lf!s{$Kp!#=M&Gp+01EfU!#9S1!sN&A!#9V'!t5+n!tO,L!tO1m!tO&I!tO?Mfv!sa$!tT+Hp+01FfV!tO2!sN&B!tO%!#:}PI!uO$Q2b!u\$O4O3fU!#:s~!#:s%}f|f{fzfvfu!$@D'!#:{-[fZf\fY!#:s%H!#:s%T!#:s~!#:s3V!x=-!#:p$T!#:pXX!#:pG^!#:p+]!#:p3X!#:p6\!#:p4WO2S3X!#:pUZ!#:p+U!#:pt]!#:p6Z!#:p3Y!#:p%Y!#:p<Y!#9W1X!#:p@YO2S3ZO3S3[!#:pBXO2Q!sL22p!t?5Y!#:p~!#:pi|O2fYf\!#:pLW!#:p;W!#:p/3B!#:p'MQ3Bp+01N!#:phL!#:p$\!#:p'\p+01T!#:p~W!#:p;W!#:pA!|t$]!#:p6]!#:p%R!s'$!#:pKQ!#:p$EQ1dfp!#9'+N!#9'0p!#9'%L!#9'>Pfyp+01Op!#<F&Kp+01IfY!#9'1!sN&E!#9'%!t3+q!t3&M!t3?Qfz!sj$!t8+Lp+01JfZ!t32!sN&FO5!#:6RM!u1$Q3!z&$NO4O3fY!#:6~!#:6$p!$$R&!tE$@f~fzfy!#xT%m!#:G/_f^f`f]!#:?%L!sb&X!#:?~!#:?3ZO2S3^O!#:B0Z!#:BX\!#:BGb!#:B+a!#:B3\!#:B6`!#:B4[O2S3_!#:BU^!#:B+Y!#:Bta!#:B6^!#:B3]!#:B%`!#:B<`!#9%1\!#:B@]O2S3aO3S3b!#:BB_O2Q!sL22p!t?5]!#:B~!#:Bhp!$4m%]f`!#:EL[!#:E;[!#:E0J!#:E'QQ3Jp+01R!#:Eh!$Li%c!#:E'!u?$X!#:E~[!#:E;[!#:EA!|w$d!#:E6d!#:E%!}Y$V!#:EKU!#:E,s!#8v%O!#8v>Tf}p+01Sp!#;Y&Op+01Mf]!#8v1!sN&IO!~S'!sr6Uf~!sQ$!sw+Pp+01Nf^!sr2!sN&JO5!#9hPQ!tn$Q3I!t{$O4O3f]!#9h~!#9h+Fp!#bF&!#x2$f~f}!#um%q!#9s/cfbfdfa!#9k%P!se&\!#9k~!#9k3^O2S3eO!#9k0a!#9kX`!#9kGf!#9k+e!#9k3`O2S3f!#9n4d!#9n4_O2S3g!#9nUb!#9n+]!#9nte!#9n6b!#9n3a!#9n%h!#9n<h!#8U1`!#9n@aO2S3iO3S3j!#9nBgO2Q3!$cX3!t?4a!#9n~!#9nlEO2fafd!#9nL_!#9n;_!#9n0R!#9n'UQ3Rp+01V!#9nhZ!#9n$k!#9n'kp+01\!#9n~_!#9n;_!#9nA!|w$l!#9n6l!#9n%Z!s'$!#9nKY!#9n$!#8c5Wp!#H{&!$%c$p!#9_&Pf`!#8f1Xp!#IS&MO5g01]9!t|%^f]Q!$^u&p!$06/!#J$0!#]I&!#qF&u!#7I7!#]_1Q39fbOSO2S3mf\fL!$`=,^g01^NS3nf]g01_^S3of\O1O2Q3mf\!tq$`T!vK+Y!u9+W!ud1!#;V+!un$Qp!#;`&!#9G,p!uCi!#sy&Q3nf^Q3of]O1!#ud$Np!#c-/Jp!#w;/Ff\fJfFfBf>f:f6f2!$F~$g01b7!so+fVO3g01cQ!s8,UO3!$c&+O{g01dlS3p!#6\$+01UO1g01fFS3qg01gcS3r!sB/!#4B$SQ3QO!%&+$i<S3sg01j]S3tg01l1S3up!w$'V!uA%!w/%!tZ$mOg01naS3vQ1o!w~+aQ3nf`Q3of_O1O2S3w!yU0!#{n+!wGoQ39feOS!%<2$201S3x!t\+w!tE;@f~!s~8bg021CS3yf0!#jW%TO1fb!#5w+F!t6&2[S3zf1g0247S3{Q3sQ13g024TS3|f!#_f$O2O3g025mS3}!s9-feQ1dQ1i!#3G&d!sm$7QS3~Q24g028gS40!sx%Q3|f!#R/'41O3Q1KQ1MQ1LQ1bO1S42O2S43O2!#EA%g029DS44g02:US45Q1of0f2Q!tp'Q41O3S46O5g02;eS47!sH'!ud%VO1Q3rQ46O1!#XL$!#95$i2J1v!s1$JOHO3i2K1LpB212Ki2L2x0!s2$LfG!#>&Up+01Ufdp!z&,!$@M$!#A01!%=y$nQ1ofg!#g1&Q1ZO2g02=6S48Q45g02>PS49!sC&!tN$sp+01YO1O1!s7&w!s73p!s73h!s73b!s7+O6S4:g02?iS4;Q!|b-!sD$S4<O1g02AAS4=Q!s3&B_S4>!s3$f1f0O7O4i2M4res!vn%MO2i2N2p3!s4$NO2!x3%D9S4?Q!x-%eQ!uI%[!uI/W!uI3W!uI3W!uI3W!uI3!s7$O6!u;+WO1O5!w]'!s;/!%9B+6p!#|^$FO3!#Bs'g02EIS4@!sY+XO1!uq$FdS4AO3O1!#AN&!#K:NX!t8%3T!v}%4O3fd!#K:~!#K:+!$A=%!#7X/!#3E$!#4E7jfifkfh!#K@%W!sk&c!#K@~!#K@3eO2S4BO!#K@/!sC+dO2S4C!#KMXg!#KMGm!#KM+l!#KM3gO2S4D!#KM4k!#KM4fO2S4E!#KMUi!#KM+d!#KMtl!#KM6i!#KM3h!#KM$4F!#KM;4F!#J41g!#KM@hO2S4GO3S4H!#KMA4EO2Q!sL22p!t?5h!#KM~!#KMlLO2fhfk!#KMLf!#KM;!yj$I!#KP-^!#KP'\Q3^p+01]!#KPhff0O2S4J!#KP&4Jp+01c!#KP~f!#KP;f!#KPA!v6$K!#KP54K!#KP%a!s'$!#KPK`!#KP$!#=N<i!~W&_Q1ZO2Q48Q45!#:y%_!#:y-[!#:y2[!#:y2[!#:y2[!#:y2!s7$O6Q!#=<0!s<$S4LO1Q4=Q!s-%>!s-$!#=2&!#=&&!#<|,Q!#<w'gQ4:p!#>0-!#;s3Y!#;s+!u~=j!#ln'!u~4`!u~/\!u~3\!u~3\!u~3\!u~3\!u~8!s<$S4M!u~&M!u~&M!u~Jh!t|&^!t|/Z!t|3Z!t|3Z!t|3Z!t|3!s7$!#?w,Z!w&7!sK%!#?u,Z!#?u0Q!#?p,!v-%!#?k\\!t-%3Zp+01]O4O3fh!#?k~!#?k+!#Qc+!#zM+Jp!$3\&!#M=6nfmfofl!#?n%[!sn&g!#?n~!#?n3iO2S4NO!#?n/4G!#?aXk!#?aF21!#?a'20!#?a3kO2S4O!#?a4o!#?a4jO2S4P!#?aUm!#?a+h!#?as!uJ$!#?a3m!#?a3l!#?a%Q!#?a<Q!#>H1k!#?a@lO2S4RO3S4S!#?aBPO2Q!sL22p!t?5l!#?a~!#?alPO2flfo!#?aLj!#?a;jO!#d0/e!#?^'`Q3ep+01a!#?^g4!%UH$4T!#?^'T!~X$!#?^~j!#?^;j!#?^A!|w$U!#?^6U!#?^%!v9$e!#?^KdO:!y`%f0!#<a;l!~W&b!#<a4b!#:c-^!#:c2^!#:c2^!#:c2^!#:c2!s7$O6S4V!#<d1!s?$S4W!#<d%W!#<d%W!#<dIk!u#&a!u#/]!u#3]!u#3]!u#3]!u#3]!#<d1]!#<d6]!#<d&!t`-lQ4V!uT0!s\4!v;&!#4U&^!#=@<`!#=@a`!t-%3!#F3%4O3fl!#=@~!#=@+!#h96!$6f+!#ckBrfqfsfp!#=L%_!sz&k!#=L~!#=L3mO2S4XO!#=L0R!#=LXo!#=LG5!#=L+4!#=L3oO2S4Y!#=L323!#=L4nO2S4Z!#=LT21!#=L+l!#=Lt4!#=L521!#=L220!#=L%[!#=L<[!#<31o!#=L?20O2S4\O3S4]!#=LBZO2Q!sL22p!t?420!#=L~!#=LlTO2fpfs!#=LLn!#=L;nO!$qA7bO2S4!#V9+dQ4^p+01e!#=YhG!#=Y$_!#=Y'_!~e$!#=Y~n!#=Y;n!#=YA!}+$`O2S4a!#=\4`!#=\%i!s'$!#=\Kh!#=\,!#9W'n!#;9%d!#;9-`!#;92`!#;92`!#;92`!#;92`!#;91`!#:[6a!s\$3h!#:N7c!#:N5JQ2;!vI$!yG$aO2S4bQ2;!wA'Cf0O1Q!%yR%!yj'!|g%0122g02HBS4c!sR%Q4bO1O2!sR%g02H\S4d!yS%!sG$4f0Q!&75%9Q1b!#?A$eO1!v{&JS4f!tS%4S4gO2g02I8!sb&!s@+O6!ti%g02IWS4h!sC$gO2Q3iO3S4ieQ4ig02Jj!ul+d!#44$bQ3if2g02LLS4j!|Q'CQ4aO1S4k!uZ$EO1O2S4lQ2FO!%|K%Q4kQ1CO2!s9$S4mg02M3S4n!uM'BQ13f!~K%0!s4%!tk%MXQ1Bf1f0O2O1!sE$B!sK%S4oQ4lQ1V!s_/4kO1S4p!sr0CO1S4q!u}$N6S4r!vg,!s%,!sk0!s1:V!va'c!th%N\!ts+O?Q1V!ts&!#9n&H!xH%S4sQ4kQ4p!s^%Q4p!#7b&!s=%O3e!vQ'Q4qg02Oc!yM$!x[+CQ2C!ta:2;!s{&!yu%!tG&0Q2EQ1C!sA&1CO2S4tO<S4uOBQ2FQ2F!s\'!wP$vO<f^O4Q4mQ4jQ28!~Q&2<!#6,'oO2O2S4w!&&e2S4xQ!&&c+!xr$wO1S4yQ2C!sR21S4zO2S4{!uF$>!sd%|Q4n!ub&28!u\$Bg02PHS4}Q4xQ4{Q4r!|d$;!v0/g02PjS4~!v8&2CQ1Vg02QJS50Q4wQ4y!w0'y!&+h2Q4z!sB'zO2S51OBQ2>!ta'!vj+!to'52O<faO4Q4|!v9%g02QmS53!v#3Q1BQ2CQ5!t1%O2S54!uQ5Q4}Q53!sN,!t;'5!vj%55!tz551O<p,2FKO4S56Q54g02SFS57!v|458!wK$C!tM&9Q57!uJ%!s<%!uJ-:Q57!tP%!sA+!tP';!s\$!xi0t!xi$5<!sU0<!uj$!sR%!#8h,u!sR%=!sR0=O1!}0$SkS5>!#=I+[O2S5?Q!#B{$!sS$5?!s1+25O2S5@!s4'4!s],]O2S5A!sG$O2!#?y-g02T\S5BQ1MQ1RO2S5C!&77$Q1MO2S5D!ss&1RO2!s?'S!si'S5!%I0%S5F!sN'!s\$GQ2Wg02UDS5H!t$%f!#7X$000i2O2Ha!}#$OS5IQ!sS$!sd'SO2S5J!to+!sI$Kf1Q4cg02UhS5Lg02VN!t8'O2Q5DeS5MO1S5NQ5!~|$1Ug02VoS5OO1Q10Q5OO1g02W[S5PQ13f!wy$Qg02X9S5RQ13!sE$XWS5Sg02Y;S5T!s;'YfS5Ug02ZES5VQ5Vg02ZeS5Wg02[ES5XQ!sQ&Q5UQ!sG$Q!sB%iS5Y!sB:\MS5Z!}D%]8S5[!#3q'5\g02][S5]g02^BS5^!sA$:O2S5_O4g02^eS5`O7S5aQ!t,9Q!t$$Q5_Q!sk$_ES5b!s7$!t4%!wa$cQ18Q1QO1O3S5dO4Q!sy%eO7g02_hS5fQ5VO1Q!uS9!tGB\g02`JS5gQ5_!t%+hQ5eO7O8g02a1!sd,WO2S5ig02aSf0f2!~6$6Q1F!#84%6g02bEf!#b}$1FO3dg02c!&>w$Cf1O3O4S5ji2P4__ffpB212Pi2Q8__varmap!s8$Qi2R5__wit!s5$Ri2S4__x!#;U$!#E+$AQ1|Q1Hf0!z;&k!#D#%B!t5%2S5lQ1Hf1!sE&m!|M-12Sf0Q4Zp!#yk$i2T7__arith!t<$Ti2U7__sat13!s7$Ui2V!s7&2!s7$V!s='W!s=&4!s7$Wi2X5cstr!s]%Xi2Y!s5$!s[%Yi2Z!s5$1!s5$Zi2[!s5$!$2m$[i2\4cstr!s4$\i2]3FK!sA%]i2^5HFRM!s5%^i2_4HLV!s4%_p!#m&$HQ4h!#BF+!uk$eO6g02cPS5ng02diS5o!#Z?-dO1!#@n+O3O1Q2J!vx$!#Iz&cO2S5p!y6$k!w?$Ip+01[!t7%Q!#B~'!#B?$cO4S5qO2f1O6!t\+g02fBS5rg02gVS5sQ5qQ4^g02hiS5t!t[/e!#7{$uO1O!#9W%SO2e!so+Q5rQ5oQ5u!t9$Q4^!sL-S5veQ5vQ!#By-!#7N0pO2O2O1S5wQ!#C2+5x!#C2-5w!#C2,5yQ!#C,<4oQ5x!#Av15wO1S5zQ4qO2Q!#BN^4sQ5wQ5!#=K&5z!#Aq'!s=$!#Aq0Q!#@n-vO<f`O4Q5y!#@c:q!#:L${!#@c35|!#@c15{O1S5}!#<I%~!#<;,60!#=}9|Q5~!#@K7Q!#@F0Q50Q5{Q5}!uX'}!#@A6!#@6252O<fcO4Q60Q56Q54Q58Q!#>2,!#=z,!#=j6v!up$61!#=>-61!#=j8w!sR%2!sR02!sR%>Q!#<y%!#=X&AO2Q!#=M7_O2!#=J5Q5CQ5FQ5IQ5KQ5NQ5Ep-0!vE$UQ!#;;-Q5QQ!#;#%Q5S!#7^8!#:a:jF!s?7f3O6S63Q5eO7Q!#8x'eO8Q5iQ5j!#7+$!#6x$!#6o$!#6g$i2`4__p!#6u$`!t{'Af1Q5kO2Q5m!#6Q-!s+$`f!&O~%Q4\O2Q4\p+01jO!#5g$T!#65$!#6A-!#66$!#6,$!#5|$!#5s$!#5j$!#5b$!#5[$!#5R$!#5J$Q1Hg02jjS64Q5s!#492dO4Q5pQ!#3g0fO1O1S65!#3g$!#3e+64Q5oQ65!s_$Q5p!sD+S66eQ66p,5DPATH!so+gO1Q!#6G0g!#6G&eQ4CO3S67p+01hf5f2p+01`!#`3$g02lBS68Q5rQ67!$3f&3|Q!$KN,gO1g02maS69!sJ$O2S6:!sO$O2Q6:O4p,5DCORE!sX+h!t\4h!t\'fQ4BO3S6;p+01if6!$G@$af2f1O8Q1A!#UW%!$Fk+!tZ1hO1Q69Q6;O!$NY%iO2S6<O3S6=O!#e3&!{`$g02o@S6>Q3rQ6=O1S6?O1S6@!|6%6@!#7i+!ss%S6!%m@+!#D#$VQ6@g030\S6BQ6?!||$6A!#ZN+3!#7},3g0329S6C!sO&O1g033US6D!s7$S6EO2Q64!t:%!#^2'CQ!s>$!s4$g0353Q1SO1S6FQ!$JZ'!uR%G!#GU$6G!xs$!s$/!vQEi!vQ%!wV1i!wV'gQ4EO3S6H!vo'jO2S6IO3S6J!vo1Q!vj&JO1S6KO1S6L!vj&L!vj-!sn$S6M!vj5LQ6BQ6K!ve%M!ve:Q6C!sJ&O1Q6D!s2$S6N!v[&H!v[2N!#B<'!vQ0!u4$O!vQ&O!vQ2!#o9Pj!{w%4Dp+01kO4O3!&P%$!#o9~!#o9$_p+01!$:x$p!$/+&!$Xo+!#oC+!$Fc1Ip!$WB0p+01Ef|f{f}fz!#oH%i!t1%25!#oH~!#oH227O2S6PO!#oH/!sC+6O2S6QO!#oUV29!#oUG?!#oU+>!#oU229O2S6R!#oU4=!#oU328O2S6S!#oUU;!#oU'26!#oUt>!#oU6;!#oU3:!#oU$6T!#oU;6TQ!#n<09!#oU@:O2S6UO3S6V!sw4!#oU06SO2Q!sL22p!t?5:!#oU~!#oUl^O2fzf}!#oULx!#oU;xO!#oU-4!$k,+nQ4Rp+01oO!&5on22O2S6Wf0O2S6X!#oU&6Xp+025!#oU~x!#oU;x!#oUAxO2S6Y!$-056Y!#oR$2!uO$3!#oRKrO:f0!#<$Ak!#<$6k!#<$&iQ4!|k$!#;}$lO!~-$Q!#;w4!t':l!t'7l!t''jQ4NO3S6Z!t-'mO2S6[O3O1S6\O1S6]!#<k%]!#<k,!sT$S6!%5J+!#<k']Q6BQ6!$kF$6^!#<k>\!#<k,!t7$_!#<k%Z!#<k1_!#<k8[O3S6`!#<k%`!#<k2!v=Lm!v=7m!v='kQ4PO3S6a!v='nO2S6b!v=%cO1S6d!v=&d!v=-!sT$S6e!v=5d!v=$c!v=%e!v=?c!v=-!t7$f!v=&a!v=2f!v=9bO3S6g!v=&g!v=0!#@$Pn!yF$Q4O!~~%4O3fz!#@$~!#@$+cp+01bp!$Pl&`p!#@,&[p!$q]4!$Fx+!#@<;!$0^$p!&#S$!#@1%m!#@1%9!#@1~!#@13;O2S6hO!#@1/6UO!#?|W=!#?|GC!#?|+B!#?|3=O2S6!&NJ42A!#?|4<O2S6j!#?|U?!#?|+:!#?|tB!#?|6?!#?|3>!#?|%k!#?|<k!#>c1=!#?|@>O2S6lO3S6m!#?|BjO2Q!sL22p!t?5>!#?|~!#?|lbO2!%8/$B!#@#L|!#@#;|O!#@#/\!#@#&2!#Y;%23!#@#g6Q!#?r$n!#?r'np+029!#?r~|!#?r;|!#?rA|O2S6o!#?r6o!#?r%!|h$7!#?rKv!$_\&!#;^Eo!#;^6o!#;^&mQ4RO3S6p!#;^%20!#?}$O1S6q!#;X%q!#;X,!sN$O!#;U3!tO>20!tO620!tO'nQ4XO3S6r!tO'1O2S6s!#=/$tO1Q6BQ6tO1O2!tT-!sS$!#<c>t!#<c,tO1S6u!#<c%r!#<c1u!#<c8sO3S6v!#<c%v!#<c0!uoL1!uo71!uo'oQ4ZO3S6w!uo'2O2S6x!uo%y!uo&y!uo2w!uoCy!uo-yO1S6z!uo&w!uo2z!uo9xO3S6{!uo&{!uo-!#?RO2!ya%Q4Y!~Q%4O3f~!#?R~!#?R+gp+01fp!$P`&dp!#?W&_p!%2EH!#?f1!%+l+!&'2$!#?U$21!#?U%=!#?U~!#?U3?O2S6|O!#?U0l!#?UXA!#?UGG!#?U+F!#?U3AO2S6}!#?U4E!#?U4@O2S6~!#?UUC!#?U+>!#?UtF!#?U6C!#?U3B!#?U$70!#?U;70!#><1A!#?U@BO2S71O3S72!#?UB~O2Q!sL22p!t?5B!#?U~!#?Ulf!#N=$C!|`$!#?XKp!%X+$!#?[8!sC&!#>`,!w,+4O2S73!#?k'6Q7!s=$7!#?khUf0O2S74!#?k&74p+02=!#?k}!u~1!#?n1!sC0!#?q8!sI&S75!#?t575!#?t%;!s'$!#?tKz!%Wl'!#;ZD3!#;Z63!#;Z%21Q4\O3S76!#;Z&4!#?t$S77!#;W$77!#;W0!sP%!#;W=!tX=4!tX74!tX'2!yZ,!t/$S78!tb'5O2S79!te%:!#<]+7:O1S7;!#<]$!sT$!#<],!s>$!#<]479O3S7<!#<]$7<!#<]-!uGU5!uG75!uG'3Q6WO3S7=!u='6O2S7>!u=%?!u=-?O1S7@!u=&=!u=2@!u=9>O3S7A!u=&A!u=+!#>rP6!wG$!w>,3!tv%7O4O3!#<i%!#?#~!#?#&kp!#q|&ip+01hp!#?+&cp!%JZW!#pn+!&-r$!#?#%5!#?#%A!#?#~!#?#3CO2S7!%8A171!#?#XE!#?#GK!#?#+J!#?#3EO2S7C!#?#4I!#?#4DO2S7D!#?#UG!#?#+B!#?#tJ!#?#6G!#?#3F!#?#%E!#?#<E!#=f1E!#?#@FO2S7!sz$G!#?#A7DO2Q!sL22p!t?5F!#?#~!#?#lj!#?#$G!|`$!#?#OE!#?#>E!#?#/6S!#>r':Q6Sp+02;!#>rhl!#>r$H!#>r'Hp+02A!#>r~!uq0!#>r5E!#>rD!}_$I!#>r6I!#>r%?!s'$!#>rK~!#>r0!#;$H7!#;$67!#;$&5Q73O3S7J!#;$&8!#>{&!$+M,!s2%Q64Q!sN$!#Rp-D!tH>8!tH78!tH'6!}M,5!#Y5%!tO$9O2S7L!#YE$!#<#8LO3S7M!#<#%M!#<#+!tdI9!td79!td'7Q6Q!tZ,:O2S7N!tZ?NO3S7!$/'%7!$/'&!#=YP:!v5$Q6Pp!|?$!#=O%G!#=O~!#=O+op!#oK&mp+01lp!#=T&gp!$/?4[p!#=cC!#n=+Np+01K!#=O%9!#=O%E!#=O~!#=O3GO2S7!$/217F!#=OXI!#=OGO!#=O+N!#=O3IO2S7Q!#=O4M!#=O4HO2S7!&U&U2K!#=O+F!#=OtN!#=O6K!#=O3J!#=O%!&U&<7!&Si12I!#=O@JO2S7TO3S7!&U&B7RO2Q7!&U&3!t?4J!#=O~!#=Oln!#=O$K!|`$!#=OOI!#=O>I!#=O0j!#=O'>Q6jp+02?!#=Og71!#=O$!&U9'7!#^%$!#=O~!uq0!#=O5I!#=OD!}_$!&UB67!&UB%2C!s'$!#=OJp+01C!#=R$!#:>D;!#:>6;!#:>&9Q6S!#:>+<!#<#%!#:;8!s~1<!s~7<!s~':Q6R!s~,=!#Tl$X!#:v%X!#:v%p,4DLSF!sd+=!$J_22=!sv';Q6UO3S7Y!yk$fKfHp+026fGfFO8!#30$g035PS7Z!v#;=!u#%7YO1O2S7[!sp$!ug%Q7ZQ7[!}r$,5DLIV!$LC'!$U%$!tb0>!tb'<Q6hO3p+02?fLfIp+027fHfGO8!$zV6!s^%!$zV%!#5G/@!#5G&!s\-!u;;@!w<7@!t`'>Q6iO3S7\!w?'A!uV&!${t-!s+&,4DFIN!sj+?!u^4?!s|'=Q6jO3S7]!t:$fMfJp+028fIfH!wB&!u$??!w=&!%vU&2@!tb-Q1D!vJ8@!vJ-S7^!#6j,Q5rQ7\O1!#8-4!#^2@A!vW7A!uY'?Q6lO3S7_!ts'BO2S7`!{s%!#^$,!sF$!#800p,3DRC!wg07\!t'$fNfKp+029fJfIO8Q1DQ!uA&!xe$A!xe%!+6?'3!#D5,`O3S7aQ2kO3S7b!sH,7aQ2mO3S7c!s7-!$>e%!xF,ALL!un07_!uI$fOfLp+02:fKfJ!t^&bQ7c!}L%!#ItHB!ve7B!ve'@Q6|O3S7d!ve'CO2S7e!#3Z&O1Q64Q!sD%!wzGC!t;7C!t;'AQ6~O3S7f!t;'D!#4l&S7g!wz-f!wz74DBUF!uL07d!t+$fPfMp+02;fLfK!{E,!w`+eO3!w8$!zu8C!~A/!$\i$!$Zr$!u6-D!u6'BQ6}O3S7h!v,+!{H,!sY1E!sY'CQ!#nm$i!{f/!uO0!#@/$38!tg$!$j:52AO4O2!s8$!#LL'!wI?D!}t&h!w''E!#O6&jO1S7kO2Q1BQ7kf0!#:Q'IfCQ6}fOO6!t2,7g!sO&gQ6}!#;J$!tq=B!tq+!v~$!#iDBE!tq&i!tq'F!#9d$lO1S7mO!#i%$mO1O2f0!%1h%If@Q71fP!%0U&Q1VQ7k!sO$j!wT$71O3!tq?C!tq1!#5T<F!{%7F!x>'DQ7B!#;l+GO2S7n!#5rCG!y{0!yM,!tq2EO4!#5zRH!t{7H!t{'FQ7C!t{,I!xv'oO1S7pf!|p3!w,%5Q7BfQ!w,+4@Q7l!uUBF!uUIDO4S7q!uXSG!uX7!vo$S7r!vT$Q7D!u[,HO2S7!$/,$7tO1!uw$!|w<7q!y%&!#7u4sO3S7uQ2kO!yH'7uQ2m!u+%!#6y07o!#6$%7C!uIII!uI7I!w{'GQ7F!uF,J!#5x&!wu:4Q7DfRO6!u:7nO3S7v!u:0v!u:;!$1p&7D!u:+7p!tX$!v\1!w_13qQ!wK02Q3sg036i!xj3FO4f0!u]$Q7F!v<5!sB&!~d%w!xK%xfPfT!vm'BQ3rf0!y~$7FO3e!$wU<p!'%F$O2O1S7y!sE$!$wX$7z!$wX-7y!$wX,7{!$wX@7zQ!$w$07yO1S7|!$wXg7yQ7|!$t~%7|!wD,yQ7|!$wX@!#Js$4S7}Q7{!$w^9p!%H~$O2S7~!$wa380!$wa17~O1S8!%6S%82Q2!$wa'83!$wa880Q82!$waJ7~Q8!%70&81!$waJp!'3m$S84Q83!$wgUp!&pN%85O2S86O1S87!#;'%2CQ86!uV%8!$ws&!#B,5!#YO$PO2S89O3S8:O1S8!$nK$8<O1S8=!sv-<!s>%>!$xk3p!%7-$O2S8?O1S8@!s[-?!s[%AQ!%7[,2@O2S8B!%7E$8C!sT&8B!$y+92BO2S8D!$y/5S8E!$y24!wn'!$y20g038GS8FQ13Q!%5M$!t~$Gf!s@$eS8H!#7c$4S8I!$y[XQ5h!%45DgQ!%4u%!+P#%2S8J!%2w&8KO7S8L!$y~'8L!$y~Da4__x!#@z$a!uo'!#ad'f1!#X6$AQ5l!%Fz$2!v`0!$z;&a!#b7-TO2S8M!#4x5>p+02W!#<Y%8NO1S8OfB!$zaBi2b5cstr!%2$$b!s+$!$zpN!~a%!|0K87Q88Q8=Q8>Q8@Q8AQ8CQ!y;?3Q1XQ5Og039CS8Pg039oS8Q!$vM$:XS8R!s1%;A!s-&b!w~+Sg03<@S8T!s@%<iS8U!#79&8VO3Q!s@$Q2EO2S8WO3g03=HS8XO2!zZ'O3!z\'Q!zW%8Gf1!z\&3O2S8YO4!zJD!z0>g03>4S8!z;%!z5%N!u5+[Q5_!tc$>WS8\Q!zE+!%%=+!{2B8\g03?>S8]!u1$JQ8[O3!sk&!zwC!zo%i2c4__x!#G-$cS8^!w\-!wh%Vf2f0O2f1!#>#&f1Q21f2f3!#M]/!{/+!s+$cS8_f0Q8OQ8MQ6BQ8NO1fAO!z@%!%&J@!z^Tf:O:!#Jy$g03?aS8`f0Q3}!#>5'S8aO2Q1VQ1Vg03A<S8b!#a}$Q1L!+cn,8cg03AYS8d!%N=$!%TC&N!s%:QO1!s$1S8!%88$8f!sc&NQ8eO1S8gO1S8hO2S8i!#m6$2?Q!t<$BoS8jf0Q7F!ty%3S8k!#`{$Q1BQ3zf0Q7wQ8aO!#w6$1Q1VQ7xQ8iO2Q!u;+8cQ8dQ7w!u&$!tJ$8!$]S$!sB%21Q8kQ8jQ7wQ21Q7FQ7x!#I%&3!#b:&O!#`n&8`f1Q!&Kj%2JO2S8l!vZ'!t@2f1!t?1S8mQ7P!tE+8jf1Q7P!sm%3S8n!uN01!#5+/!t;'O3S8oQ8l!ue/!#5Z$8o!vx%pQ8m!ur5!sD$!ur;nQ8jQ8o!ur$PQ8p!#Fx&!ur+!#vLPJp+02H!uP&K!#vL&W!#vL~!#vL'!#}f$>p+02=p+02<p+028p!$Vi%!#ve2!$5J6!$M_1!#vy+^p!&,@$!#Gm%!t=%U!#vL~!#vL3WO2S8qO!#vL/!sC+V!s>+!#vVQY!#vVG_!#vV+^!#vV3Y!&}I52]!#vS4XO2S8r!#vSU[!#vS+V!#vSt^!#vS6[!#vS3!&6:$S8s!#vS;8s!#T-,!v7$!#vS@Z!~0%t!st4!#vP08rO2Q!sL22p!t<5Z!#vP~!#vPk2>!#vP$[!|d$!#vPD85!#vD<YO!$Ln7LO2S8u!#vQ'NQ8up+02OO!$~\oR!+5M%8v!#v[&8vp+02U!#v[~!uk%!#v[<!sC+!#v[<YO2S8w!#v[58w!#v[%S!s'$!#v[NS!#v[&8`f3Q3}f!wN'!#;b:3!#:/0Q7Q!#;_-3Q7Q!sg%!#9{%!#;\%4!#;\/4p+02M!|R%xQ3}!s7-!#;e3x!#;e$y!tV34!#;_3!#<%2x!#<%=jf4Q7T!tD%3Q8jQ8xQ21Q7TQ8y!#<5$M!#<5,!#^:$8d!#Ze-M!#Ze$!#\x,M!#\x&KQ7TO3S8zO2!zW$!uz&6!uz06!{?%!uz${Q3}!s70|!u}4{!u}%}!u\/f0!uxB{!#@V2~!u{26!|o,!u{${!s>$uQ8!'wn$2OO3S90!y`0If0Q8d!uk1S91g03DC!v;0!uu$6!ur&5!ur05p+02N!ua$92Q3}!s7-!uo392!t/%3!uS09!xjB!s\$!xj=5!~j,KO2S9!z=$N!uz%92Q21Q94Q9!$O7%N!xw5j!xw/N!xw4N!xw'LQ94O3S95O2!w/-!y#+7Q8:Q3}!#Xt'!ut28;O1S96!uR2!t4+OO1!{iD:!u}<f0!x_$:!#5o/MO2Q96!um%P!um,!xf,j!ul0!uI+S97g03Ec!sD095!sG+4!xv%!{=/!{01!uN/N!uN7!zw097Q!zS,Q89Q11!yr%O2S98Q4cQ98!|&$1EQ98Q3|!#>l$Q!#o}$!sT+!sE,:p+02S!sE&!&rL/!#;1$3np+01]Q3op!&N-%2S99Q!&rU,!$-U$Bp+0!#:X$@p!#FR9;p!$?^&9p!#Fa-!$VM$!{n$!zL$!wV$!wO$!y`$0p!$>p9!#G1E!$Ud$Q3!&>H$!&sK$Q!&sF%p!uV$9!%'1$p!u95!u&,!tZU_Q3yQ3tQ3!xt$Wp!w&%p+02Vp!#<\$!&qF$2P!|<$1_Q8DO4Q3zf;!#34'f1O3Q3}f!tQ$TO2!#KZ$bQ1!&sb1Q3~Q24!#l2'f3O3Q!&s8,Q44!&'4%0!t`,Y!tT%!t`$X!tq$O3S9:!tJ,3O3S9;O5Q!&sG%Q9:!u$&R!&sH$9;!&sH0!s+$JOHO3Q68!#l92RO!xG$Uf2f<O4!%<H&9;!#JU%!#z?5f4!#}{%9!,8I%9<Q8!%PG%!#Wg%!sX35O3O1S9=!#xZ$9=!#UD$!~>'UO2S9>O!#ye,!$%A9f6!sn%!$_O,!s2%Q!se%!$6J5f7!t{%O!$5f5f8O3S9@O2Q1HQ9@!$Hz&1EQ16Q!$45,f9O3O1Q7ZfC!x#$!#v36!&X<-!#In/^!$2z>f<!sA$!$2;4!sQ6;!sQ+!#w_:^!tR-S9A!#ID,!xc3\!#z9Ef=!vX%!wn,]O2S9B!#sI11DQ!t9&!sJ$_!$/z;f=O3S9C!$/y$9D!sG,9C!$/y$9E!s7-!$/y/!t3$DQ9EO!$/O>f>!xY'O1Q9B!uM;?O3S9F!{#%G!uS,_O2S9H!uS3!u81>!$,Q>a!wD0I!$,T%9HO2!wO>a!wO/!tI/!tO'BQ3zfIQ9FQ3}!$:@$b!#=$09G!#:P:a!#<xD!u~$!#?w;!sp/Q9H!tK%!#?t$FQ21Q9HQ9G!#4W$b!#Z|T!#;6'2Mf@Q1Y!#MZ&Y!#MU/Y!#X$',3s!t\%df1O2!xD%f!#a=$9JO4g03GCS9K!y-+!sB%O2S9LO4f0O4i2d2x!+t]&0!#M7&d12=!#7e$o!#\A~!#\A+Wp!#9a'p+02Tp+02Pp+02Op+02Fp+02Ep+02Dp!#=VH!#=3+6p!&Hx$0p+02a!t=&m!#\A~!#\A3oO2S9!%a{+!#\A0nO2S9NO!#\DV31!#\DF37!#\D'36!#\D23!xz$!&bp435!#\G330O2S9!&bpU33!#\G+n!#\Gs!uJ$!#\G233!#\G23!,,_%9!&bp<9!&aW131!#\G?32O2S9RO3S9!&bpB9PO2Q9!&bp3!t?42!#\J~!#\Jl!'<+$!#Fu$6!$StN2!$|?+!#\V421O!#\V7dO2S9T!#\V'fQ9!sT$g!#\Vpj!#\V%9U!#\V&9Up+0!$2h$!#\V|21!#\V=!sC,!#\V;2!}v$V!#\V59V!#\V%k!s'$!#\VNkO:i2e3CR2pB112ei2f4XBUF!s4$fi2g4XALL!s4$gi2h3XRC!s3$hi2i4XFIN!s4$ii2j5XLIVE!s5$ji2k3LS!sk%ki2l3RC1!s3$li2m3AO!s3%mi2n3OL!s3%ni2o3NA!s3%oi2p3NI!s3%pi2q3D!s3&qi2r2DP!s2$ri2s3ENT!s3$si2t5Ecore!s5$tf!#P\3=!{6&Q1Y!#@]%1f0O4!#Pi6a!#Pi%`!#Pi%!'D@$9WQ!#Pi-!#:HT!#Px~!#Px5!#Pi%e!#Pi4aQ9Wp!u9:!u&,!tZUb!#Pi/Zp!#3G+Yp+02X!#Pi'S!#Pi$!'Er+!{9$4Q3zf>!#]%+!wo+!,Q`$3Q3}!$,f,!uR$!#Q$B!sj,4f3O4S9X!#Q8E\!t{%!u/$[!u@$O3S9Y!tg,9XO3S9Z!#Q9-Y!uP&U!#Q9%Z!#Q9MU!#Q9$X!t{,3f2O4f?!#QF,Z!#QF<!s],5f4O!#QS'[O!#QS$[Q!#u:&EQ!#QS6!se,6f5!se%S9\!#Q`%!%eP$8r!#QSE!sn,7f6!sn']!#Q`,]!sr-!$a+6!sf+8f7!u='O!$`U6!sO+9f8O4O3S9^!#M/$9^!#Qz;!s[,:f9!t+%Q7ZfF!#R/;_!#R/:a!$^'?!t5+=f<!t5&!#R<F!s^,<f;!s^-Q1DQ9I!#>z,!yR3_!$M;F!t'+>f=O4S9_!#R82`O2S9`!#R85I!un,b!$[4<9_O3S9!$[4%9!$[4,9!$[4%9c!s7-!#R94bQ9!$ZbA!u8+?f>O4S9d!#RI-`!unD@f?!y?%!$/V$9f!uq,bO2S9g!#RV?Q9d!#RW>dO!$Y&39gO!#RT>d!#RTGLQ9eQ3}!$^1$e!#RT1f!#RT:d!#RTEe!#RTGdO1Q9g!tK%!#RT$eQ21Q9gQ9!%Ge$2e!#RT+g03G[!#RP&!#RB+!#R4LefA!#R4'A!u:$4Q!#R+-!s:%2O4f@O4S9hp+022!#Qh~!#Qh+Zp!#:`'p!#da'p+02Rp+0!#>K$Hp+02Gp!#>UH!#>2+9p!#G~$0p+02d!t=%30!to%S9i!#Qk~0Q9RO!#Q^/9OO!#QQW4!#QQG:!#QQ+9!#QQ34!$-o538!#QN43O2S9!%mEU36!#QN'31!#QNt9!#QN66!#QN35!#QN%!%mE<9!%l+134!#QN@5O2S9lO3S9!%mEB9jO2Q9!%mE3!t?45!#QN~!#QNPS9n!#QQ>Y!#42$6!|V$!#QQ'S9o!#QTF4!#{+$pQ!#QW94O!#QW7gO2S9q!#QW'iQ9qp+02j!#5^$S9r!#QZjm!#QZ&s!#QZ's!~z$!#QZ~!v6'Q!#QZ94!#QZD4O2S9t!#QZ6t!#QZ%n!s'$!#QZ&S9uO!#Q]AS9vp+01n!#L/,20!#N_%o!#N_%n!#N_$wp!#b4/!#7J+Np+0!#7r$!#NjT1!#LC/ip!#<{$p+02hp!#WC$!#Iq%b!$#D$!za-T!#LC&MfAQ3}!$qN$f!#L'%24!#L'9fB!#KhCk!tH%!tT$j!te$O3S9xfC!#KY-x!tf&dO1Q3rfC!#KX8S9yg03I6!#Ra020Q9!'og/!vu8Qp!#f:/!w+,Lp+02Kp!$ET&!#;iT!#S@U!#RM$24!#RM%1EQ!#QK$nO2Q9yQ9yf>Q1l!s>,o!$#=$8!s5%20Q1l!uw/3!yy%22!yy%2!#jj%z!v30!#>N+!#iG1!vB~!vBP!v3&7O!$%}$5i2u2c!#6^$up+01Cf1f0O6i2v1E!s<$!'lH$uQ1l!|~/1!v'&0!|~&oO1!#~q-p!um0!u^,!u6U2!|{0!{A$!#EB%!}/$h!|{+c!|{%2!|{,U!|{'NfBQ3}f!tP$g!|{'5!|{;C!|{D!y5$h!tT%!}/$jO3S9{fD!|{/{!tf&e!|{%D!|{7f0OIS9|f0i2w1!&}6$wi2x2c!,cE$xO8Q1lQ9|!#FIG9z!zE$!'DZ&2V!uT$iQ1Ag03JMS9}p!#We'p!#F>/!wp,!z7Qf1f0f2OC!t1%K^S9!&#_%3!wK,ZO2S:0p!}P':f0O6!sV%M4S:1!#8y-6O2!#=$-6O2Q:0!xm0!}-$k!w?%!z=$mO3S:!'x=%2h!xp%7Q:0!#Y6$!t;'!xO2F!xO;:2fG!x1-!t#/Q3rfG!x1'!#:?,?!s-&JO2i2y2ms!s4$yf2O5g03NLS:3!#3G+f0Q3zfPfDQ3}f!~`$iO2O3!''$'E!x?$S!#3f+Q3of!$;$$!#L:~!#L:~!#L:,9iQ9n!#OgNjfF!#Og'F!#Og5F!#Og'E!x^%7f0ORQ!#Cv,3!#Cv$!#C\-9r!#B?09q!t0&E!#{c%:!%pE$!tU,ifEO2Q:!t0$!#C^%!#Ah$!#@82O2f0!wb;!#6+$4!xI&3!xB%!}d9Q!}_%]p!#bW&!}i,!#6[+!#8zP!}_-Q!}Z6\O2S:5p!wy'<!|E'!}U18O2S:6!}X/!s8$7Q:5!}[/!#C[$m!}[$3!xi$oO3S:8!|Z&j!}[%9Q:5!w{%<!}[9H!}[<8fI!}[/!t#-Q3rfI!}[A!}U&4O5Q!}P-5!}P%RfFQ3}f!{_$k!}P'!x6/!#;<&5!x6&4!x6F^p!x;5!#>_+!#>7P!x67!$u7,]O2S:!x1$:p+02=!x699!#6e09O2Q:9!x00!#6^$!x0%1!#K'%S:!$;Z&k!x0%:Q:9!x0%=!x09I!x0<:fJ!x0/!t#-Q3rfJ!x0H5!x016f1Q3zfSfGQ3}fSp+02!&Q?$4Q!#6R-5!#6R$6!#6R~!xbrp!#CP/=p!wA$!#6R$h!#[f%4!$-P~!$-P23!#Ng%Q!#[m+!&1`X38!#[mG>!#[m+=!#[m38O2S:;!#[p4<!#[p47O2S:<!#[pU:!#[p+5!#[pt=!#[p6:!#[p39!#[p$:=!#[p;:=!#ZW18!#[p@9O2S:>O3S:?!#[pA:<O2Q!sL22p!t?59!#[p~!#[pP!#?MNnfJ!#?M'J!#?M5J!#?M'I!#5F$;!#\o1!#6q-!$/847!#\b1:7O!$/+;8!#\S8kO2S:@!#\S'mQ:@!u/$!$/+&!#@^-:@!uA&I!#@^&A!#@^1mfIO2Q:A!si/!#[H>8!#[H>8!#[H9:6!#[95:6!#[9$32!s'$!$,m8O2f0!#7#'!#Sz&7!#7f%6!#<_E`p+02_p!#7,/!#F^+!#SzP!#<_66!#<_+_O2S:Bp!#7H&?!#<_8;O2S:C!#<b-!s8$DQ:B!#<e/4p!$;o$p+03!}Y$2O3S:!,H;%2m!#<e$<Q:B!zE%?!#<e8K!#<e;EfL!#<e-!t#-Q3rfL!#<eG7!#<e09f4Q3zfVfJQ3}fVp!$@?$!-_j$3OcS:F!#<j+8!#<j$9!zT%G!#<m}ap!xu5!#LU+!#YqT!#W>+!}-$=!#<m%k!#<m%7!#<m~!#<m&:!-TF%!#<c&:;!#<cX;!#<cGA!#<c+@!#<c3!z|$H!#<c4?!#<c4:O2S:I!#<cU=!#<c+8!#<ct@!#<c6=!#<c3<!#<c%J!#<c<J!#;J1;!#<c@<O2S:KO3S:L!#<cBIO2Q!sL22p!t?5<!t?,S:M!#<f~!#<fq31fMO2S:N!#:N%!$mw$:O!#<l1M!#<l'L!#5M$>!#r]:`!#[^$=!}^$!#<v4:!#<v2D!#<v<;!#<D/9!,\b'30Q9N!u2$!#<i69!uA'L!#<i&P!#<i030fLO2Q:P!si/!#<i>;!#<i>;!#<i:C!#<i6C!#<i%5!s'$!#<i8g03P>!#6|'!#Ug$!#<[Abp!#6n4!#WV+!#iaP!#<[68!xN,aO2S:!sx$>p+02A!#<[8=!#R<0=O2S:RQ:Q!#<X/!$O;$!#<X$!v/$4O3S:S!#;W%o!#<X$>Q:Q!z1%A!#<X8M!#<X;SfN!#<X-!t#-Q3rfN!#<XFS:Tf9O5Q:Gg03PY!wY0!#<>+:Tf9f1O7!y<,@!&et'5O2!v7/:!yb-2!-RN+5!vN1!sL/13!&gJ'!sL$|!sL9>!&gV'!sL$~!sL3B!|k2:O2Q3zfWfKQ3}fW!{~$O2O3O!-Px+!v<-!#>e}!zzop!#o&/Ap!yV$!#>e$l!#>e%8!#>e~!#>e'!,sE1:>!#>eX<!#>eGB!#>e+A!#>e&:K!#>X4@!#>X':H!#>KU>!#>K+9!#>KtA!#>K6>!#>K3=!#>K%U!#>K<UQ:M!#>46=O2S:VO3S:W!#>4BHO2Q!sL22pQ:U!#>41=!#Sq~!#Sq{32fN!#Sq'N!#Sq5N!#>''M!#LR+!#Sq/!#8N,!#=y4;!$1U<<O!$\'=<!#>,0M!#>,'1Q9!}q$2!#>,7MQ:OO2S:!'8G$Q:NQ:X!sT/!#=p><!#=p><O!$/}C<O2S:!'7m6:!'7m%!#;&$6!#>#8f0!#8z17O2Q:Y!#8n68O2Q:R!#8b68!#8b0=!#8b88!#8b0=!#8b8=!#8b$ZfNQ3}fZp!$=0$!#8b/8!u=,!tt5!#iJ1>!#:d89!u$1>!u$99!u$1>!u$9>!u$%[fOQ3}f[p!$?Z$!u$09!t~+!#:b|fp+02ep+02dp+0!$jF$!#RS+!$,UT!#w}+Ep+02B!#:b$30!#:b%<!#h8~!#h83>O2S:ZO!#:o0V!#:oX@!#:oGF!#:o+E!#RV3@!$E&6D!#RS4?O2S:[!#;-UB!#;-+=!#;-tE!#;-6B!#;-3A!#;-%\!#;-<\!#:+1@!#RS@AO2S:]O3S:^!#;EB[O2Q!sL22p!t?5A!#;E~!#;E|6fR!#;E'R!#;E5R!#;E'!#K?%C!#RJ:!$>n%B!}_$!#;O4?!#;O<@O2S:_!#;R<@!#;R0!&EM'35Q9j!u;$!#;R7j!uM&Q!#RY&!,tA%!ur+5fQO2Q:`!si/!#;g>@!#;g>@!#;gD!u^$a!#;g6a!#;g%:!s'$!#;g>!#9W,;O2Q!vU+!#9K/<!#9K0A!#9K8<!#9K0A!#9K8A!#9K$^fRQ3}f^p!#te$!#9K/<!ty'!tX5=!tX1B!tX9=!tX1B!tX9B!tX%_fSQ3}f_p!#vj$!tX0!/Jt%!#:{}!$E_$p!$G?'p!#;$&!%]m$p!$AfR!#fP+!$p~$!#:{%4!#:{%@!#:{~!#:{3B!x5-!#:x$!-n]X3D!#:xGJ!#:x+I!#:x3D!#:x6H!#:x4CO2S:b!#:xUF!#:x+A!#:xtI!#:x6F!#:x3E!#:x%c!#:x<c!#9_1D!#:x@EO2S:dO3S:e!#:xBbO2Q!sL22p!t?5E!#:x~!#:x|:fV!#:x'V!#:x5V!#:x'!$tI%G!#:x:i!#:x$!%rl$!#:x4C!#:x<!-Qi+!#:u5D!#:P/:<!#:u'9Q:<!u8$!#|;7<!uJ&U!#:u&f!#:u19fUO2Q:f!si/!#:u>DO2S:g!#:x<D!#:xD!si$h!#:x6h!#:x%>!s'$!#Oa?!#9++?O2Q!t`1!#8x&@!#8x0E!#8x8E!#8x$bfVQ3}f!#sj%!#8x0@O!#:P/!t0,A!t01F!t09F!t0%cfWQ3}fcp!#pV$!t00!'yh$!#:$|!$JK$p!$Nz&!$X|$p!#N>&!$BI6!#:<@!#az+!t,$J!#:$%8!#:$%D!#:$~!#:$3FO!#:$2d!#:$X!/%_G3!/%_+3M!#:$3HO2S:!'ZH43L!#:'4GO2S:!$l%V!/%y+3!/%yt3!/%y63!/%y33!/%y%:!$l%<:!$jh2H!#:'@IO2S:lO3S:!$l%B:jO2Q:!$l%3!t?4I!#:'~!#:'|>fZ!#:''Z!#:'5Z!#:''Y!#:'$K!#:':!$KL$!#lV$M!#:'4G!#:'<H!#:'>H!#:'0H!#:''=Q:H!u8$!#:'7H!uJ&!,5n%S:n!#:'1=fYO2Q:n!si/!#:'>H!#Mz>!}@$o!#:'B!sL$p!#:'6p!#:'%B!s'$!#:'?!#8_+CO2Q!tC%!#8S2I!#8S$ffZQ3}ffp!#Y^$!#8S/DO!$~u$R0S:q!#8Xy!$L>%p!$\;&np!#Kn/!$926!#8g@!#_k+Pp!y|%0p+03;!t=&G!#s;~!#s;'lO!#8N0i!#8NXK!#8NGQ!#8N+P!#8N3KO2S:r!#8N4O!#8N4JO2S:s!#8NUM!#8N+H!#8NtP!#8N6M!#8N3L!#8N%t!#8N<t!#751K!$1a-u!#8Q6LO2S:vO3S:w!#8QBsO2Q!sL22p!tB5!-~P,S:x!#8T~!#8TrAf]!#8T']!$2z$y!#8W1]!#8W'\!#8W$N!#8W9!$B4%!#C3$!-~H5J!#8W<!{7$z!#8Z<!sF${!#8]-ZO2S:|!#8`%@Q:Z!uD$!#8`7Z!uV&!,EY$:}O2S:~O2S;0!#8f/@f\O2S;1Q:~!sr/!#8i>K!#8i>K!#KkDKO2S;2O2S;!&JY%;4!#8l-;2!#8l%E!s'$!#8l6fEQ:F!#7U'E!#7UH!/hmVFO9!#821!#8,1mp!#\u/!#8,OVp!#pr/Op+02L!#82%:!t=&F!#82~!#82'iO!#820j!#82XJ!#82GP!#82+O!$+G's!#7}4N!$+G+l!#7pUL!#7p+G!#7ptO!#7p6L!#7p3K!#7p$;5!#7p;;5!#6T1J!#I@7:rO3S;6!#7`BlO2Q!sL22pQ;5Q:u!#7F~!#7FhQ;1Q:}!#7-1\!#7-'[!#7-$M!#7-/F!#H_+o!#7-$L!|Z$!#7-3S;7fI!#71/!#l+%EO!#~]/!&M>$;8Q!#7:9JO2S;9!#7:-VO2S;:!#7:%?Q:!$4D$!#7:7!%R+%f!,Y'$2S;;!#Ht1?f[O2S;<Q;;!sl/!#FD&EO2O2S;=Q!#7@+|!u<-|!u<3>!sO'!#Gl+!sO$~!sO3?!y]$!/dP2EO2S;@O!#7l8!v#$AO2S;B!#7l%CO2S;D!#7o,AQ;@p+03D!s'$O6S;!sN$FO2S;GO2S;HO2S;IO2S;Jg03RJ!#7v&!$Z7$I!$?s%!+Qd$;KQ;7fIg03S!0${%EQ;K!$Dq@3!$m},p!$}z'p!#He&!$Tz6!#7^<!$Dq6H!#>E+!tr$!z;$Np+02Q!$Dq8MO2S;M!z//!s8$NQ;L!$Dt/Fp!#lu$p!#;N&DO3S;O!$Cs$3?!$Dt$NQ;!$L#%Q!$Dt8]!$Dt:;Of^!$Dt,!t#/Q3rf^!$DtF!wU$fA!wH$!wK@3!wP6!#^i+!$A`6!wP=!wK7I!wK,!|,$!$-?+R!wK9N!~Q1NO2S;QQ;P!wH0Gp!#o;$!wT+EO3S;R!vG&@!wH%OQ;P!wH%R!wH9^!wH<Rf_!wH/!t#-Q3rf_!wH/S;S!wK;f0O1!wB~!wB53OCQ!t]5Q!#BQlH!#BQ3!}{op!$4O/Qp!|T$!#BQ$<!t=&!/Qu~!/Qu':sO!#BQ0!$u>Y!/QhG3!/Qh+3!/Qh':v!#BQ4!/Q^+:!&Y_U3!/QQ+3!/QQt3!/QQ63!/QQ33!/QQ%;!+Y3<;TQ:x!#S%6MO2S;UO3S;!+XtB:rO2Q;!+Xt3;!+Xt13M!#dT~!#dT|Bf^!#R~'^!#dT5!,YW$;WO2O4f]!#5W$Of2!#Bv,HQ!#;R-Q2uf2!#Bl$f0!#4W8!$Xy$p!#4a-!#Mx,!$?g+!#4aFf1f0f5!#8s0K!#8s+4O2S;!~h$!~^$T!#8s8P!#8s0PO2Q;X!#8p/Ip!#}}$p+03Hp+03GO3S;!%pj%3B!#8p$QQ;X!v?%T!#8p8`!#8p;Yfa!#8p-!t#-Q3rfa!#=:8!vy66!v~5!#Qx,!$Cg1!v~Bf2f0f6!vy1L!vy,5O2S;Zp!$0,&U!vy9Q!vy1QO2S;[Q;Z!v|0Jp!#t,$!w0+HO3S;\!u{&C!v|%RQ;Z!v|%U!v|12!v|&a!v|<\fb!v|/!t#-Q3rfb!v|7Q!#;+lL!#;+3!wlop!$4X/Up!vH$!#;+$!/PL%3!/PL~!/PL33N!ve%Q!#;6';!+T_X3!/PIG3!/PI+3!/PI33!/PI63!/PI43OO2S;]!#;MU!/PI+3!/PIt3!/PI63!/PI33!/PI%;^!#;M<^!#:K1!/PI@3!}]$_O3S;`!#;dA;]O2Q!sL22p!t?5Q!#;d~!#;d|Ffb!#;d'b!#;d5b!#WY'a!#4J$Sf6!#;a,LQ!#5x-Q2uf6!#;a+!#7],!x\$!%l~$p!~y'!#G++!$,8+!~yGf4f0f8!#7]0N!#7]+7O2S;!sZ$Tp+02W!#7]8SO2S;b!#7`-!s8$cQ;a!#7`/Lp!$'3$p+03Kp+03JO3S;d!#6_%E!#7`$TQ;!v<&W!#7`04!#7`%c!#7`;dfd!#7`-!t#-Q3rfd!#7`0!vn,9!vs6!#Jy'!$D4,!vsGf5f1f9!vn1O!vn,8O2S;!si$Up!#V9$!vn7TO2S;f!vn/!s8$gQ;e!vn0Mp!$'H$!vz+KO3S;h!um&F!vn%UQ;e!vn%!t<+!vn%5!vn&d!vn91Q;hfe!vn+1Q!t#/Q3rfe!vn/Q!#;HlP!#;H3:!wl6!#D;+!$Hz1!wlF!#k0+Yp+02V!#;H%!/P+%3!/P+~!/P+33RO!#;H2_!#;HX!/P%G3!/P%+3!/P%33!/P%63!/P%43!~=$i!#;HU!/P%+3!/P%t3!/P%63!/P%33!/P%%;j!#;H<j!#:/1!/P%@3UO2S;kO3S;l!#;HBiO2Q!sL22p!t?5U!#;H~!#;H|Jff!#;H'f!#;H5f!#;H'!#4B%Wf:!#;H,P!#6$+9O2S;mp!#ud&YQ2uf:!#;U'!#7_$;p!~{5!#GJ+!$Tw6!~{=f7f3f;!#7_0R!t],;O2S;np!#3C&[f4!#7_6W!#L-0WO2Q;n!#7Y/Pp!$&P$p+03Op+03NO3S;o!#6X%I!#7Y$XQ;n!v=%!t6+!#7Y$8!#7Y%g!#7Y84Q;ofh!#7Y'4Q!t#/Q3rfh!#7Y2!u`'S!u`,<O2S;pp!#5s&\f5!u`7X!u`1XO2Q;p!u`0Qp!#Y/$!ul+OO3S;q!t_&J!u`%YQ;p!u`%!t6+!u`%9!u`&h!u`95Q;qfi!u`+5Q!t#/Q3rfi!u`,Q!#:9lT!#:93>p+03=!vV$p!zP'!#?+'!$I32!zPF!#bz+]p+02Z!#:9%!/OJ%3!/OJ~!/OJ33!/OJ3;k!#:9X!/OJG3!/OJ+3!/OJ33!/OJ63!/OJ43WO2S;!#c&V!/OJ+3!/OJt3!/OJ63!/OJ33!/OJ%;!'=c<;!'<M13!/OJ@3YO2S;tO3S;u!#:9BrO2Q!sL22p!t?5Y!#:9~!#:9|Nfj!#:9'j!#:95j!#:9'i!#6z&>!#:9,T!#5x+=!$#6$Z!}\$Q2uf>!#:6+!#6N%U!sT,!'?>$!~2%^f7!#5;$!0|v&Vf!|#%g03U6S;!zL$8!zY$g03VHS;wQ1op+02_f8O3g03WZS;x!sL$p+02\!t5,?O2O4!}d'!#7R0\!#7R0!s5$!s]'@O2S;y!#7_/Up!#U&$p+03Tp+03SO3S;z!#6^%N!#7_$]Q;y!vE%`f9!#7_-=!#7_%l!#7_89Q;zfm!#7_'9Q!t#/Q3rfm!#7_wX!#7_3Bp+03!$;4$!v]$p!#?6/!#SU+!$781!#7s;!#SZ+ap+02^!#7_%!/Lj%3!/Lj~!/Lj33ZO2S;{!#7b1t!#7bX!/LjG3!/Lj+3!/Lj33\O2S;|!#7e4!/Lm43[O2S;}!#7eU!/Lm+3!/Lmt3!/Lm63!/Lm33!/Lm%;~!#7e<~!#6L1!/Lm@3]O2S<0O3S<1!#7eB}O2Q!sL22p!t?5]!#7e~!#7e|Rfn!#7e'n!#7e5n!#7e'm!#4F$_fB!#7e,X!#5I+A!#77$^!}b$Q2ufB!$7u&1!-Q9%!#7C%Xf:!{`%!#7>$!%]R%!#79'bf;O3Q!#74$;!t@$!t2,B!#74-!se%<!se2cf<!se+<p+02`!se,CO2S<2!%}_&!#7t0`!#7t0`!#7t-DO2S<3!#7t/Yp!#QV$p+03Xp+03WO3S<4!#6s%R!#7t$aQ<3!vT%df=!#7t-A!#7t%p!#7t8=Q<4fq!#7t'=Q!t#/Q3rfq!#7tw\!#7t3!$0V$p!$8a&Cp!#7y&>p!#y98!#80A!#P++e!xY$!#7t%!/Js%3!/Js~!/Js33^O2S<5!#7t0<0!#7tX!/JsG3!/Js+3!/Js33`!#HX6!/Jp43_O2S<6!#7qU!/Jp+3!/Jpt3!/Jp63!/Jp33!/Jp%<7!#7q;<7!#6X1!/Jp@3aO2S<8O3S<9!#7qA<6O2Q!sL22p!t?5a!#7q~!#7q|Vfr!#7q'r!#7q5r!#7q'q!#4C$cfF!#7q,!#Fs,EO2S<:p!#Zc&eQ2ufF!#7t1!#6|$>!#6|1ff?!#6|'?!t2$!s|,FO2S<;!#6|&!sY+gf@!sY+@p!&c0$!sY'GO2S<<!&1-$!#7U0d!#7U0d!#7U-HO2S<=!#7U/]p!#Nr$p+03\p+03[O3S<>!#6T%V!#7U$eQ<=!v8%hfA!#7U-E!#7U%t!#7U8AQ<>fu!#7U'AQ!t#/Q3rfu!#7Uw`!#7U3Jp!$'B'p!$AH'p!#Hd&!#qF6!#7i@!#YE+i!xK$!#7U%T!t=&`!#7U~!#7U3b!v_,!#7R%8!#7RXd!#7RGj!#7R+i!#7R3d!#7R6h!#7R4cO2S<?!#7RUf!#7R+a!#7Rti!#7R6f!#7R3e!#7R%@!#7R<@!#691d!#7R@eO2S<AO3S<B!#7RB?O2Q!sL22p!t?5e!#7R~!#7R|Zfv!#7R'vO1O1S<C!#7U1v!#7U'u!#4C$gfJ!#7U,!#FU,!#zI$!#cy$iQ2ufJ!#7R2!#6j&ifB!#6j'C!sz$!sl,JO2!#6g6g!#6g0g!#6g-KO2S<D!#6g/`p!#QO$p+03_p+03^O3S<!&,5%3Y!#6g$hQ<D!uJ%kfD!#6g-H!#6g%w!#6g8DQ<Efx!#6g'DQ!t#/Q3rfx!#6g0!u@1h!u@1h!u@/LO2S<F!u@0ap!#P6$!uL+_O3S<G!t?&Z!u@%iQ<F!u@%lfE!u@/I!u@&x!u@9EQ<Gfy!u@+EQ!t#/Q3rfy!u@'Q!#9#ld!#9#3Np!$$}&!$$v$p!#9+&Fp!#kF4!#~m6!#9;0!#Ze,mp+02j!#9#%X!t=&d!#9#~!#9#3f!#9#3A!#9#Xh!#9#Gn!#9#+m!#9#3h!#9#6l!#9#4gO2S<!%o}Vj!#9#+e!#9#tm!#9#6j!#9#3i!#9#%I!#9#<I!#7f1h!#9#@iO2S<JO3S<K!#9#BHO2Q!sL22p!t?5i!#9#~!#9#|^fz!#9#'z!#9#$L!#9#1z!#9#'!#gi%kfN!#9#,!#G},!#y5$!#eA$mQ2ufN!#k0'!#610j!#610j!#61-NO2S<M!#61/!s>$_!#61$!|H$aO!&jp%3\!#6-$kQ<!%r+%nfG!#6--L!#6-%{Q43O2S<N!#613H!t6,dp!#S6$!tB+bO3S<Of|!#6O'HQ<!$dQ&]!#6O$|!#6O-!tB%M!tB&|!#7J8I!t?,e!uC%2!tK+cO3S<Pf}!t?+IQ<P!t?&^!t?%}!t?%Q!#7flh!#7f3Rp!#~P&!#~I$p!$=X'p!#kM4!#|B6!#7z1!#ZW'!$<R$n!#7f%\!t=&h!#7f~!#7f3j!#7f3J!#7fXl!#7fF42!#7f'41!#7f3l!#7f540!#7f4kO2S<Q!#7fUn!#7f+i!#7fs!uG$!#7f3n!#7f3m!#7f%R!#7f<R!#6M1l!#7f@mO2S<SO3S<T!#7fBQO2Q!sL22p!t?5m!#7f~!#7f|bf~!#7f'~!#Z;5~!#7c'}!#5v$ofR!#7c,h!#6v+!#y9$2n!}\$Q2ufR!$KT+EQ1dfO!#5,%~!#5,8L!#5,+hp!#R&$p+03gp+03fO3S<Up!0[_$!#50%LQ<U!#50%aO1Q3r!sE%!#53'!t#+M!t#,ip!#OS$!t3+gO3S<Vp!0[7$!t#&MQ<V!t#&b!t#+BO!'5n%!#62il!#623Vp!#|{&!#|t$p!$8A'p!#ic4!#zm6!#6F1!#Y4+5p+032!#62%`!t=&l!#62~!#623n!#623S!#62W40!#62G6!#62+5!#62240!#6264!#624oO2S<W!#62T42!#62+m!#62t5!#62542!#62241!#62%X!#62<X!#4q040!#62?41O2S<YO3S<Z!#62BWO2Q!sL22p!t?51!#62~!#62|fp!1'/$!#65$!s3%!#683!s=,2O4!#3H$!}H%fV!#6>,l!#6>+!#w[%!s'$5Q2ufV!#6>'!#4y'O!#4y+kp!#NU$p+03jp+03i!'`k$!'0n+P!sS,lp!#OR$!s_+j!#G#'e!#59'EO1O5!zc$!$~B'!s/~!s/=fQ1fQ2Vg03XjS<[Q<[Q1EQ2Hfig03Z>S<\g03[NS<]p!#7y&!#7r$p+03ff?f>f=p!#I`'fef<f;f:f9f8f7f6p!#{_'p!#6s9!#F;2f5f4f3f2OOf1g03\^S<^!tH$O1g03^2S<_f0O1Q5fQ1dO1S<`fag03_BS<aQ1oO1O7O3i2z3f!'4a%zO2i2{2F!s4%{O2i2|2t6!s4$|O2i2}2t5!s4$}O2i2~2t!#3x$~O2i302t3pB0130O2i312a7!s4$1O2i322a!sl$32O2i332a!sl$33O2i342a!sl$34O2i352a!sl%5O2i362a!|y$36O2i372a1!s4$7O2i382t!sB%8O2i392t!sB%9O2i3:2t!|M$3:!#;`mp!#;`3Zp!$$g&!x#,!wp,!#mn1!#~Y6!#;t1!#[m+9p+03!'14%3!'VH%40!#;`~!#;`242!#;`3Y!#;`X!'VOG4!'VO+4!'VO34!'VO64!'VO4!#Rh$!%|QU4!'VO+4!'VOt4!'VO64!'VO34!'VO%<!%|Q<<!%{814!'VO@45O2S<dO3S<!%|QB<bO2Q<!%|Q3!t?45!#;`~!#;`|jp!1:v$!#;`+G!#;`8G!#;`-!#hx$37fZ!#;`,p!#;`+!#{f%6!}h$Q2ufZ!#;`%MQ!#:F~!#:FIQ!#:A-kQ<\Q!#:7$k!v/'!#:A%!#:7+!#ZH$fg!#:74!#5@6!#:A<!#:7-Q!#:2$kO1Q!#:,%<`fcQ!#9x,p!#9q%p!#9k%p!#9e%p!#9_%p!#9Y%p!#9S%p!#9M%p!#9G%p!#9A%p!#9;%p!#95%p!#9/%p!#9%%p!#8{%p!#8u%!wg~!wgVl!wg,lp!wl1f@!wg'ep+03dfh!wg5[p!wlO!wg6l!wg0d!wg~!wgJ!#=Pmt!#=P3!ui$!w3$\!v\+!vM,!#r?1!$+T6!#=d1!#aW+!wn$!'82%3!'82%44!#=P~!#=P36!#=P3!&#yX4!'82G4!'82+4!'82348!#=P6!'8/447O2S<f!#=PU!'8/+4!'8/t4!'8/64!'8/34!'8/%<g!#=P<g!#<71!'8/@49O2S<hO3S<i!#=PBfO2Q!sL22p!t?5!'8/~!'8/|!'g?$K!#=P-K!#=P8K!#=P-J!#=P$;f^!#=P,t!#=P+!$$5%:!}h$Q2uf^!%B[2!#8^~!#8^Fn!#8^+np+03mp!#8h'fB!#8^&!#Ph%j!#8^4!#521!#8hA!#8^5n!#8^/f!#8^~!#8^B!wV~!wVMo!wV,op!w[1fCf?!wV%!#UE$fk!wV5!#9g6!w[=!wV6o!wV0g!wV~!wVB!#=-mx!#=-3!#Xi$p!$2`'!vJ1!#w_1!$0[6!#=B1!#hS+Ap+03!&xd%3!&xd%48!#=-~!#=-3:!#=-3h!#=-X!&xnG4!&xn+4A!#=-3<!#=-6@!#=-4;O2S<!&=~U4!&y,+4!&y,t4!&y,64!&y,34!&y,%<!&=~<<!&<e14<!#=-@=O2S<lO3S<!&=~B<jO2Q<!&=~3!t?4!&yD~!&yD|42p!1sC$!#=-+O!#=-8O!#=--N!#=-$?fb!#=-,x!#=-+!$+a%>!}h$Q2ufb!#=-~!#=-9!#8M6q!#8M'4!#nQ$p!#8W'fEfA!#8M$!#Nm%m!#8M4!#4|+!#8WF!#8M441!#8M/i!#8M~!#8M:!wE~!wEDr!wE,2!wJ2!0sy$p!#S9'fn!wE5a!wJP!wE62!wE0j!wE~!wE:!#<dm|!#<d3fp!#VZ'p!$9L'!vG+!#nDAp!#<x4!#iW+Ep+03!&zf%40!#<d%!&zf~!&zf34>!#<d3!%m`X4!&zcG4!&zc+4!&zc34!&zc64!&zc44?O2S<n!#<dU!&zc+4!&zct4!&zc64!&zc34!&zc%<o!#<d<o!#;K1!&zc@4AO2S<pO3S<q!#<dBnO2Q!sL22p!t?5!&zc~!&zc|46p!,qw$!#<d+S!#<d8S!#<d-!,-S$3Cff!#<d,|!#<d+!$3?%B!}h$Q2!34k$!#<d~!#<d,!#8<6t!#8<+4p+04!xr$!#8F$fHfDf@p!#N:+p!#8<4!$Ex$p!#8FI!#8<54!#8</l!#8<~!#8<2!w4~!w4;u!w4,5!w92fIfEfAp!#RM'fqf=!w43d!w9P!w465!w40m!w4~!w42!#<Blp+01A!#<E3!#pr,p!#ZK&!vG,!#p\Kp!#<Y&!#hL+Ip+03!&|0%4!&|0%4!&|0~!&|034!&|03<p!#<EX!&|0G4!&|0+4!&|034!&|064H!#<E4CO2S<!%G:U4!&|0+4!&|0t4!&|064!&|034!&|0%<!%G:<<!%Ey14!&|0@4EO2S<tO3S<!%G:B<rO2Q<!%G:3!t?4!&|0~!&|0|4:p!1ul$!#<E+W!#<E8W!#<E-V!#<E$Gfj!#<E+!~h$!#<H+!&|?$!#s4$IQ2ufj!#<H~!#81;w!#81+!$-m$p!#8;'fKfGfCp!#Me+sf?!#812!#J>6!#8;<!#8157!#81/o!#81~!#81&!v{~!v{2x!v{,8!w$2fLfHfDp!#Qg'ftf@f<!v{1g!w$P!v{68!v{0p!v{~!v{&!#;~pE!#;~3!#oV2!vD1!#o@Pp!#gD/!t,$!&~-%4!&~-%4!&~-~!&~-34!&~-3<!%KVX4!&~-G4!&~-+4!&~-34H!#;~6!&~'44GO2S<v!#;~U!&~'+4!&~'t4!&~'64!&~'34!&~'%<w!#;~<w!#:e1!&~'@4IO2S<xO3S<y!#;~BvO2Q!sL22p!t?5!&~'~!&~'|4>p!-<d$!#;~+[!#;~8[!#;~-!&9G$3Kfn!#;~0E!#;~+!+J`%J!}k$Q2ufn!#;~z!#7x6z!#7x+:p+04!|X$!#8&$fNfJfFp!#M8+v!1WW%!#7x,!$Nx2p!#8&?!#7x5:!#7x/r!#7x~!vj~!vj%{!vj,;!vo2fOfKfGp!#Q%'fwfCf?f;!vj/j!voP!vj6;!vj0s!vj}!#;\pI!#;\2!#in3p!$={/!#iXPp!#f</Qp!&l{$0p!$6Z$!t=$!3#J~!3#J34J!#;\3x!#;\X!&T]G4!&T]+4!3#G34!3#G64!3#G44KO2S<z!#;\U!&Tt+4!&Ttt4!&Tt64!&Tt34!&Tt%<{!#;\<{!#:C1!3#G@4MO2S<|O3S<}!#;\BzO2Q!sL22p!t?5!&U3~!&U3|4Bp!0JD%!#;\'_!#;\8_!#;\-^!#;\$Ofr!#;\0!&eS+4!+pt$!#p|$QQ2ufr!#;\q!#7g6}!#7g+=p+04<p!#7q'fQfMfIp!#L]+y!#{R$!#7g-!$KS2p!#7q?!#7g5=!#7g/u!#7gv!vY{~!vY,>!v^2fRfNfJp!#P='fz!1oa'!vY+m!v^P!vY6>!vY0v!vYu!#;:pM!#;:3!#WN,p!#BQ%!$<+,!#W8Kp!#;N&!#e1+Up+03!&Ta%4!&Ta%4!&Ta~!&Ta34!&Ta3<|!#;:X!&TaG4!&Ta+4!&Ta34!&Ta64!&Ta44OO2S<!/ihU4!&Ta+4!&Tat4!&Ta64!&Ta34!&Ta%=!/ih<=!/hO14!&Ta@4QO2S=1O3S=!/ihB<~O2Q=!/ih3!t?4!&Ta~!&Ta|4Fp!0g{$!#;:+c!#;:8c!#;:-b!#;:$Sfv!#;:0M!#;:+5!#;:$R!}k$Q2ufv!#;:h!#7V5p+01A!#7Y+@p+04?p!#7c'fTfPfLp!#L,+|!#z'$f<!#7Y+!$IQ2p!#7c?!#7Y5@!#7Y/x!#7Yn!vKuB!vK,A!vP2fUfQfMp!#OW'f}!#yB$f=f9!vK&!$;J-!vPF!vK6A!vK0y!vKm!#:vpQ!#:v3!#VT2p!$$s-!#V>Qp!#d%/Yp+03!&T7%4!&T7%4!&T7~!&T734!&T73=1!#:vX!&T7G4!&T7+4!&T734!&T764!&T744SO2S=3!#:vU!&T7+4!&T7t4!&T764!&T734!&T7%=4!#:v<4!#9]1!&T7@4UO2S=5O3S=!'@`B=3O2Q=!'@`3!t?4!&T7~!&T7|!1tf$g!#:v-g!#:v8g!#:v-f!#:v$Wfz!#:v0Q!#:v+9!#:v$V!}k$Q2ufz!#:v_!#7H9D!#7H+Cp!#QQ%!#7R%fWfSfOp!#O8-1@!#x\$f?f;!#7K&!#\e6!#7U<!#7K5C!#7K/{!#7Kf!v=lE!v=,D!vB2fXfTfPp!#Nt-1A!#wv$!#>1%!v=$3!vBP!v=6D!v=0|!v=e!#:ZpU!#:Z3!#R$2p!#{9-!#QjQp!#c#/]p+03!&TX%4!&TX%4!&TX~!&TX34!&TX3=5!#:ZX!&TXG4!&TX+4!&TX34!&TX64!&TX44WO2S=7!#:ZU!&TX+4!&TXt4!&TX64!&TX34!&TX%=8!#:Z<8!#9A1!&TX@4YO2S=9O3S=:!#:ZB7O2Q!sL22p!t?5!&TX~!&TX|4Np!1xG$!#:Z+k!#:Z8k!#:Z-j!#:Z$[f~!#:Z0!&T9+4!&Tg$!#mg$]Q2uf~!#:ZV!#7:9G!#7:+Fp+04Ep!#7D'fZfVfRp!#NU-1C!#w8$!2O]&p!$E\5p!#7D?!#7:5F!#7:/~!#7:^!v+cH!v+,G!v12f[fWfSp!#N6-1D!#vR$!#=Y&p!#_&8!v1>!v+6G!v+/p+01@!v/]!#:;pY!#:;3!#@n,!v2'!#ym,!#@UKp!#:O&!#b$+ap+03!&W4%4!&W4%4!&W4~!&W434Z!#:;39!#:;X!&W1G4!&W1+4!&W134!2|u64!&W-44[O2S=;!#:;U!&W-+4!&W-t4!&W-64!&W-34!&W-%=<!#:;<<!#8z1!&W-@4]O2S==O3S=>!#:;B;O2Q!sL22p!t?5!&W-~!&W-|!0}#&!#:;,o!#:;8o!#:;-!&wu$!}H$1C!#:>0Y!#:>+!&W@$!#lk$aQ!,hi%!#:AM!#729J!#72+Ip+04Hp!#7<'f]fYfUp!#40-1F!#uu$!#^4&p!$Cf5p!#7<?!#725I!#722B!#72V!uvZK!uv,Jp!u{1f^fZf!~b$!#MY'1G!#u:$!#=2&p!#^14!u{Bf6!uv4J!uv3C!uvU!#9zp]!#9z3!#@D2p!#gm/!#@'Pp!#a+/ep+03!&Y:%4!&Y:%4!&Y:~!&Y:34^!#9z3=!#9zX!&Y7G4!&Y7+4!&Y734!&Y764!&Y744_O2S=!&HcU4!&Y7+4!&Y7t4!&Y764!&Y734!&Y7%=!&Hc<=!&GJ14!&Y7@4aO2S=AO3S=!&HcB=?O2Q=!&Hc3!t?4!&Y7~!&Y7|4Vp!0SX$!#9z'!0Yk$!#9z3!s=&!#9z$2!s,%!36R$G!#9z0]!#9z+!'\e%b!}n$!#9z%G!#9zD!#6y9M!#6y+Lp+04Kp!#7''f`f\fXp!#3z-1I!#tZ$!#]C&p!$As5p!#7'?f8!#6y3L!#6y2E!#6yN!ueQN!ue,!$&w%!uj+faf]fYp!#6f-1J!#st$!#<Z&p!$3l0p!ujEf9f5!ue2M!ue3F!ueM!#9Xpa!#9X3!#<l2p!#cA/!#?PT!#`&+ip+03!&[=%4!&[=%4!&[=~!&[=34!&[=3=!&I<X4!&[=G4!&[=+4!&[=34!&[=64!&[=44cO2S=C!#9XU!&[=+4!&[=t4!&[=64!&[=34!&[=%=D!#9X<D!#8?1!&[=@4eO2S=EO3S=F!#9XBCO2Q!sL22p!t?5!&[=~!&[=|4Zp+027!#9X-7!#9X87!#9X-6!#9X$gp+01K!#9X0a!#9X+!'Vo%f!}n$!#9X%K!#9X;!#6h9P!#6h+Op!#aj%!#6r%fcf_f[p!#3l-1L!#s<$!#\R&p!#l~9!#6r<f;f7!#6h1O!#6h2H!#6hF!uTHQ!uT,Pp!uY1fdf`f\p!#6G-1M!#rS$!#<#&p!$1v0p!uYEf<f8f4!uT0P!uT3I!uTE!#96pe!#963!xS-p!#<G&!#b<+!#<-S!#^},mp+03!&[L%4!&[L%4!&[L~!&[L34!&[L3=E!#96X!&[LG4!&[L+4!&[L34!&[L64!&[L44gO2S=G!#96U!&[L+4!&[Lt4!&[L64!&[L34!&[L%=H!#96<H!#7u1!&[L@4iO2S=IO3S=J!#96BGO2Q!sL22p!t?5!&[L~!&[L|4^p!,b/%!#96';!#968;!#96-:!#96$kp+01O!#960e!#96+M!&;&,m!#96%O!#962!#6W9S!#6W+Rp+04Qp!#6a'fffbf^p!#Kk-1O!#qp$!#[U&p!$>/5p!#4$?!3Br&!#6W,R!#6W2K!#6W>!uC?T!uC,Sp!uH1fgfcf_p!#6$-1P!#q/$!#;L&p!#n59!uH=!$0,%3!uC-S!uC3L!uC=!#8lpi!#8l3!x?3p!#P~/!w~Qp!#]o-41p+03!&\R%4!&\R%4!&\R~!&\R34!&\R3=I!#8lX!&\RG5!&\R+5!&\R34!&\R65!&\R44kO2S=K!#8lU!&\R+4!&\Rt5!&\R64!&\R34!&\R%=L!#8l<L!#7S1!&\R@4mO2S=MO3S=N!#8lBKO2Q!sL22p!t?5!&\R~!&\R|4bp+02?!#8l-?!#8l8?!#8l->!#8l$op+01S!#8l0i!#8l+!'Vw%n!}n$!#8l%S!#8l+!#6F6V!#6F+Up+04Tp!#6P'fifefap!#ER-1R!#pC$!#ZX&p!$<35p!#3r?!$Ot%5!#6F,U!#6F2N!#6F6!u26W!u2,Vp!u71fjfff!~R$!#J]'1S!#oW$!#:q&p!#l`4!u7B!$--&OOf2!u2&V!u23O!u25!#8Jpm!#8J3!ur3p!#MK/!wjU!#\a+5p+04!&^j%4!&^j%4!&^j~!&^j34!&^j3=M!#8JW50!#8JG!&^j+5!&^j35!&^j65!&^j44oO2S=O!#8JT5!&^j+4!&^jt5!&^j65!&^j35!&^j%=P!#8J<P!#7105!&^j@51O2S=QO3S=R!#8JBOO2Q!sL22p!t?5!&^j~!&^j|!0^5&!#8J,!&^j82!&^j-2!&^j$!}H$1W!#8J0m!#8J+!&^p$!#gL$5!#8J%W!#8J'!#65-Y!#65+Xp+04Wp!#3K'flfhfdp!#Dz-1U!#nk$!#Y[&p!$:45p!#3d?!$MS&OOf4!#65%X!#652Q!#65-Q2JQ2!$;K,Yp!ty1fmfifep!#Fu-1V!#mz$!#:9&p!$'q0p!tyE!$'y&OOf5!tt&Y!tt%1!tt+R!tt,!+zpop+021!#7~3Zp!ur5!#LZ+!uYU!#[Q+9p+04!&[0%4!&[0%50!#7~~!#7~252!#7~3!29yX5!&[0G5!&[0+5!&[0354O2S=S!#8%4!&[3453O2S=T!#8%U!&[3+5!&[3t5!&[365!&[335!&[3%=!-$`<=!-#^15!&[3@55O2S=VO3S=!-$wB=TO2Q=!-$w3!t?4!&[3~!&[3|4jp+02!&[3-2!&[382!&[3-2!&[3$47!+|+-p!/+//!$R8$!~_$6!}q$Q!+|21yQ1dg03`\S=Y!'7|,45O!'7|-!s5$=!'l7%!2wK$S=ZQ!sY1!-vM0!s5%!tU'Z!s3'f!u3$S=[g03b1!6-z'!{?$O!-m9%f!wY$S=\f}f3f2g03cE!#40'<!~]$p+04\!#4:&5!#?+$p+04op+04m!vp'!$5h+4`f3f2f0O@O3i3;2HopB013;i3<2_H!s2$<i3=2H!&kX$=i3>1a!s1$>Q1dQ=ZQ=[Q=!,s]$h!#9#$!#PV%<f!z'4!s++13>p,8LAW_KEEPp!#G9&5p!#6M4!u/$Yp!#7O&6!sD01S!sI1!#`S$g03dfQ=X!tV%!s:%f0p!21I&Df~OGQ1A!#95%!tA/!sv3!tA%O7!#98&!sS0!tU3YQ20O7O2!t%0!#[A'1T!wR+Zp!#9r&7!t%1!#[n+!s'$:!s]'4Z!t%$!#;_p3!#;_3!yN$[p!#;i/!#Ln+!$05,p!#;iH!#^:+;p+048!#;_%f!#;_%2!#;_~!#;_&=S!#;U1!4``X56!#;UG<!#;U+;!#;U36!#LU6:!#;R'=V!#;EU8!#;E+3!#;Et;!#;E68!#;E37!#;E%]!#;E<]!#:+16!#;E@7O2O3S=!-$tB=VO2Q=!-$t3!t<47!#;B~!#;B|lp!,T]%!#;B'I!#;B8I!#;B-H!#;B$9!#I^+!~63fpflfhp!~</1Y!#~B$!#KV&p!~OT!$;f&OOf8!#I^%\!#I^$4!#I^'U!#I^+S=_!#=10!/%<+4[!#N1$8p+04;Q2uQ=_!#N/&!#6W+!#j|'!|V%!#;?+!uZ$9!#6W0!#kV+!s'$=p!1T;%4]Q20O!#7s$!#6FY!#5<$!#[++>p+05!wH$^!ta+;O@!#8c/!#[_+?p+055p+04_!t]$!sm$!#88$1EQ1d!tr%1wQ1cg03eGO2S=`!#47$1{Q14Q14g03f_S=aQ!6<b,Q1[Q3{!~P$3f0!}d$40!s5-4S=b!#@0-<O2O3i3?2pnpB013!te%!t6$g03g6S=cQ1?!v#-+!%FO$!si-;O2S=d!ti%=cQ2<!vK0!sV'=!sV/O3!,<4+=dO!,<$+!t74O!3?X$4!te%!}[0Q!#;[o8!#;[3ap+04`!wh+!xC$!#;e+!$/p2p!$E'5p!|K0!#aP+@p+04!-i9%4!-i9%57!#P<~!#P<39!vb,!#;e$!s@+8!s>+!#;oQ!-iMG5!-iM+5!-iM35;!#;o6!-iJ45:O2S=e!#;|U!-iJ+5!-iJt5!-iJ65!-iJ35!-iJ%=f!#;|<f!#:f1!-iJ@5<O2S=gO3S=h!#<#BeO2Q!sL22p!t?5<!#<#~!#<#{51p!,@F%!#<#'N!#<#8N!#<#-!'_B$4>!#<#+!~Z3fufqfmp!~`/1^!#r,$!#^c&p!~sT!$N&&OOf=!#<#%a!#<#$9!#<#'Z!#<#-i!#<#0!-eo+4!'`d$!#9P$@Q2uQ=i!#<#4!#ax+Ap+057p!u_'!uZ$>!#9s1`Q!#9f2Q!#9a$!#970?O2S=j!#qP$!#94$8!#8Y'!#7v2A!#9/0>O2S=k!#9/=A!#9/0>!#9/1k!#9/;A!#9/08O!#9/3!u]+a!u]I@O2!uZ/9!uZ<BO1Q=j!uK>B!uK1?!uK2j!uK<B!uK19!uI3!#;Rl<!#;R3!tO$!vN$!z,$bp!#;W&!|<$!u?$!$2S2p!{q?!#P9+Dp+04A!#;R%o!#;R%;!#;R~!#;R3=!y,-!#P9$g!#;HX?!#;HGE!#;H+D!#;H3?!#;H6C!#;H4!|J$!,`~U5A!#;H+<!#;HtD!#;H6A!#;H3@!#;H%m!#;H<m!#:/1?!#;H@@O2S=nO3S=o!#;HBlO2Q!sL22p!t?5@!#;H~!#;H|5p!0v4$!#;H+R!#;H8R!#;H-!-RK$4!%VI,!~P3fyfufqp!~V/1b!#s>$!#;J&p!~iT!$-t&OOfA!#;H%e!#;H$=!#;H'^!#;H-p!#;H0<!#;H+!'ef$!#qS$DQ2uQ=p!$0v+!#8;&c!#8;HCO2S=q!#8>-<!#8>;E!#:r0BO2S=r!#8M=E!#8M0B!#8M1r!#8M;E!#8M0<O!#8M1!uH@D!#:]0=!uE<FO1Q=q!u6>F!u61C!u62q!u6<F!u61=!u41!#:[l@!#:[3ip+04hp+04gp!#~r%!#:`$ap!#}H5p!{+D!#XY+Hp+04E!#:[$53!#:[%?!#:[~!#:[3A!xp-!#:[$n!#:[XC!#:[GI!#:[+H!#:[3C!#:[6G!#:[4!|3$!-,MU5E!#:[+@!#:[tH!#:[6E!#:[3D!#:[%!-,M<=!-+115C!#:[@DO2S=uO3S=v!#:[BsO2Q!sL22p!t?5D!#:[~!#:[|9p!0NM%!#:['V!#:[8V!#:[-!-R-$4F!#:[+!~P3f}fyfup!~V/1ffq!#:]-p!~iT!$/@&OOfE!#:[%i!#:[$A!#:['b!#:[-w!#:[0@!#:[+!'ir$!#e0$HQ2uQ=w!#:[+!#7~>FO2S=x!#8%-?!#8%;IO1Q=x!#8%=I!#8%0F!#8%1x!#8%;I!#8%0@O!#8%/!tY6J!#;{0GO2S=y!th>J!th1G!th2y!th<J!th1AO!#9iwD!#9i3mp!#l4%4kp!#|h%!#9n$!td$!#vm6!z:A!#V>+Lp+04I!#9i%7!#9i%C!#9i~!#9i3EO!#9i2u!#9iX!6pIG5!6pI+5!6pI35G!#9i6K!#9i4!|7$!&=}U5I!#9i+!6p%t5L!#9i6!6o|35!6o|%=!&=}<=!&<d15!6o]@5HO2S=|O3S=!&=}B=zO2Q=!&=}3!t?4H!#9i~!#9i|=p!0$p$!#9i+Z!#9i8Z!#9i-!-Ql$4!%Eb,!~P61Bf}fyp!~Y/1j!#b$$!#9n&p!~lT!$B0&OOfI!#9l%m!#9l$E!#9l'!'Nf,S=!%\/02D!#9l+l!#9l$Ip!%SR$uQ=!%\0+!#7[5L!#7[0!2=x'!#7X7M!#7X0J!#7X0!sm-JO2!#7d;M!#7d0DO!#9L0!tD5N!tD1K!tD<K!tD>N!tD1!#5D,!#9$l!,}T3!$6o2np!#9,&ip!#t54!yNF!#Sv+Pp+04!-R3%5!-R3%5G!#9$~!#9$3IO!#9$2!&;kX5!-R=G5!-R=+5!-R=35K!#9$6!-R:45JO2S>0!#9$U!-R:+5!-R:t5!-R:65!-R:35!-R:%>1!#9$;>1!#7g1K!#9$@LO2O3S>!&;hB>0O2Q>!&;h3!t<4L!#8}~!#8}|Ap+02^!#8}-^!#8}8^!#8}-!,~:$4!%B/+!~M7!31<$Bf}p!~Y/1n!#_`$!#9&&p!~lT!#tO&OOfM!#9$$5!'Jf%I!#9$'!'FJ,S>3!#9$0!-<k+50!#9$$Mp!%RX$uQ>3!#9$-!#774P!#770M!#77;N!#77=Q!#770H!xx%g03gOp!0sq%5Hp+05Gp+05F!|`&sp+05DO1O1S>4!s:&w!s:-5!s:&p!s:-6!s:&h!s:-7!s:&b!s:-8p!,@h%1MO;!#4==p!0uj%5!'-w+5I!yQ,c!st%9O2!214$!s:+g03hkS>:!s:/!#Yl&!0j,1!sn-;O2!vH$6D!sr2jHS><!s:/!#4x&i3@2p!|x$3@O2i3A2!3y@$3!%Cs%!uM0d!s%$!uM+!t^&J!4b`35J!wH/!2:W$!wE-!s7/p!s73h!s73b!s7+!4xC'!v/+4=!s51>!uY4!4ba6!4NK&!yQ$!u$&HQ>4Q>5Q>6Q>7Q>8O6!xO$!+ly,!xN<!#<E$!2yA+5J!xN,!0k=&!xK+!0m+$!xF+d!xF-I!xF6!sf&!xC1!sj&<!s5/!#:8-3@!uc%!x2E20!#MF'!x24K!x2/G!x23G!x23G!x23G!x23G!x23d!x21d!x21d!x2L!4SZ%5I!u$/E!u$3E!u$3E!u$3E!u$3!0D<$!xx$b!+b1pp+02!&Xu35!$[W$p!$>C%53p!#D:/!#|p6!#8[@!#V<+Up+04!&Xu%5!&Xu%5!&Xu~!&Xu35!&Xu3!s@+!3{d/!#D:N!&Y#G5!&Y#+5!&Y#35!&Y#65!&Y#45OO2S>=!#D:U!&Y#+5!&Y#t5!&Y#65!&Y#35!&Y#%>>!#D:<>!#B|1!&Y#@5QO2S>?O3S>@!#D=B=O2Q!sL22p!t?5!&Y#~!&Y#|5F!#9f$2Q>9!#D1'>;!#C}&!&Xg$4!%==+!~B7!2n4$Gp!3Dh%!~Q,23f~fzfvfrfnfjf!#au+!~dLfb!%&?$OOfR!#D$%6!#D$$N!#D$'!'<u,S>A!#D$0!&Z_+5!&Z_$!#iz$UQ2uQ>A!#D$'!#;c=2p!#`O1!#;c+!,uS%!#;c+!s7$!#;c+!s5%!#`_'!#;c3!,v;&!#;c/!sj&<!s5/!#;cY3!tJ&N!#;c4N!#9a-J!#9a2J!#9a2J!#9a2J!#9a2!0?F$!#;c,gO!#;c/!s5&>!s5/!#;cF21!u$&L!u$/H!u$3H!u$3H!u$3H!u$3!s7$!#;c$e!#;c'!vk=4!#Sn'!vk4O!ti/K!ti3K!ti3K!ti3K!ti3K!vk3h!vk1h!vk1h!vkL2!u$&M!u$/I!u$3I!u$3I!u$3I!u$3I!vk,fO!'B7p2!&]M35:p!#vh%58p!$CM%53p!$XX&!$%c6!#3|@!#\b+Yp+04!&]M%5!&]M%5!&]M~!&]M35!&]M3>?!#?DX!&]MG5!&]M+5!&]M35!&]M65!&]M45SO2S>!7,zU5!&]M+5!&]Mt5!&]M65!&]M35!&]M%>!7,z<>!7+a15!&]M@5U!#\X$D!#?ABBO2Q!sL22p!t<5!&]J~!&]J|5J!#88$!#\X,!&]J82!&]J-2!&]J$4!%B#+!~M7!3g/$!#?^'!~\,!2Ax$C!#?^-!~rU!%Vy$fZOOfV!#?\%!'@Y%R!#?\&23!#?\-E!#?\0!&_E+5!&_E$!#oj$YQ2uQ>E!#?\8!#9d06!|z&Q!#9d4Q!#7b-M!#7b2M!#7b2M!#7b2M!#7b2M!#9d2j!#9d0j!#9d0j!#9dK!u$'P!u$/L!u$3L!u$3L!u$3L!u$3L!#9d+iO5p,7PTR_SDX!uD$!tr%!#60'!#5z&!zS'!sF'S>FO1!vf03!sY0wQ!sG'w!sG9p!sG+p!sG9h!sG+h!sG-!sD'b!sD+!wK+3!}o'!u2;Np!0Y>%>G!u2-N!u27G!u2-N!u27G!u2-N!u27G!u2-N!u24G!u2-N!u2,Q!#>8oV!#>83?p+05>p!#{<%5<p!~s/!#Ve$!$-76!~]<!#Vj+^p+04!2MO%5!2MO%5!2MO~!2MO35WO!#>81!s@+!2MLZ5!2MLG5!2ML+5!2ML35!2ML65!2ML45XO2S>H!#>BU!2ML+5!2MLt5!2ML65!2ML35!2ML%>!,J`<>!,IG15!2ML@5ZO2S>JO3S>!,J`B>HO2Q>!,J`3!t?4Z!#>E~!#>E|Op!0tv$!#>E+l!#>E8l!#>E-k!#>E$\!#>E+!~Z6!3fR$Pp!3Or%!~i,!1l5$Hp!6+K+{fwfsfo!#3,Tfk!%l'$OOf[!#>K%?!#>K$W!#>K'8!#>K-L!#>K0V!#>K+!-8I$!#u:$^Q2uQ>L!$TP/!#8>2Pp!/[E$!#8;,P!#8;4!sV,Qp!0{9$S>M!#8M,Q!#8M6M!#8M,Q!#8M6M!#8M,Q!#8M3M!#8M,Q!#8M0!tg7Rp!/;}$S>N!tg-R!tg7N!tg-R!tg7N!tg-R!tg4N!tg-R!tg'Q!#:4oZ!#:43Cp+05Bp!#|K%5@p!#:9&;p!#Em%!$/C7!zA<!#QP+bp+04_!#:4%M!t=&Y!#:4~!#:43[O2S>O!#:70>!,M#X5]!#:,Gc!#:,+b!#:,3]O2S>P!#:04a!#:04\O2S>!,M&U5_!#:0+Z!#:0tb!#:06!2;#$S>RO1S>S!#:6+!5YV$S>!/,{<>!/+y15!&_o,O2S>U!#:94^O2S>VO3S>!%M8B>QO2Q>!%M83!tB4^!tB,S>X!sO%S>Y!#:?~!#:?lSp!/YS$!#:?'30!#:?7!s=&!#:?%o!#:?$`!#:?+!~e6!3cB$!#:D'!~t,2@!#:S&!#:D4p!#3;Sfo!#:D$OOf_!#:B%!'-m%[!#:B'<!#:B-Z!#:B0Z!#:B+!/D9$!#kO$bQ2uQ>Z!#:B4!#8%,Tp!/Ei$!#7~,T!#7~4!sV,Up!/At%>[!#88,U!#886[!#88,U!#883[!#88,U!#88-!tD7Vp!1dU%>\!tD-V!tD7\!tD-V!tD4\!tD-!sD$!#9Tr^!#9T3!$22$p+05Ep+05Dp!#9Y&?p!#qF8!ySB!#XF+fp+04c!#9T%Q!t=&]!#9T~!#9T3_O2S>]!#9T1!0M4X5aO8S>^!#9WEg!#9W+f!#9W3aO2S>_!#9W4e!#9W4`O2S>!8%6U5c!#9W+^!#9Wtf!#9W6c!#La3b!#9Q%a!#9Q1S>bQ!#9T+a!#881!&_I,S>cO2S>d!#9W4bO2S>eO3S>f!#9WB`O2Q!sL22p!tE5b!tE/g!tw'h!#9W~!#9WlWp!/>K$!#9W+4!#9W84!#9W,3!-HP$4d!#9W+!~h6!4~H,Tp!~w/2D!#M1/!#9\2p!#3ASfs!#9\$OOfc!#9Z%!'&p%_!#9Z'!'&p,S>!%6j1^!#9Z+!/<[$!#eM$fQ2uQ>i!#9Z4!#7d,Xp!/>0$!#7a,X!#7a4!sV,Yp!1C$$S>j!#7s,Y!#7s3j!#7s,Y!#7s+!sy7Zp!/-|%>k!sy-Z!sy4k!sy-!4p1'!#8llb!#8l3Kp!#k0%5Ip!$D4&Dp!#?t&!#v$6!xe@!#Rb,jp+04g!#8l%U!t=&a!#8l~!#8l3cO2S>!/~V1>e!#8lXeO8S>m!#8lEk!#8l+j!#8l3eO2S>n!#8l4i!#8l4dO2S>o!#8lUg!#8l+b!#8ltj!#8l6g!#8l3f!#8l%p!#8l3q!#8l,p!#7M1!&^],S>rO2S>s!#8l4fO2S>tO3S>!+N,B>oO2Q>!+N,3!tE4f!tE/!$xj%S>w!#8l~!#8ll[p!/7o$!#8l+8!#8l88!#8l-7!#8l$h!#8l+!~h6!4w4,Xp!~w/!&K7%!#8q=p!#3DS!#_G$fkOOfg!#8o%K!#8o$c!#8o'D!#8o-x!#8o0!2F5+5J!#8o$gp+04jQ2uQ>x!#8o4!#7D,\p!/+P$!#7A,\!#7A1!sS,]p!1=&$!#7P,]!sS$:F!#7Pm!&^+35Np!#t,%5Lp!wu'!#=h+!#o6+;p!wAH!#Ok,!%tJ$!#7P%!&^+%5!&^+~!&^+'>t!#7C1!%0IYhO8S>y!#7CE!&]}+5!&]}35hO2S>z!#7C4!&^$45gO2S>{!#7CU!&^$+5!&^$t5!&^$65!&^$35!&^$%>|!#7C3}!#7C,|!#5|1!&^',S>~O2S?0!#7C4iO2S?1O3S?!$cnC{O2Q?!$cn4!tE3!&^1,S?!#nx%S?4!#7C~!#7Cl^p!/7S%?5!#7F+;O1O1S?6!#7I4!s@&7O2S?8!#7O$!&^C$4!,\#+!~g71cp!4o+&[p!~v/2!sD$Wp!4Vy&!$-v01Cf~p!#3CS!$/A&OOfj!#7O%N!#7O$f!#7O'G!#7O,?9ORS?:!#7R-!&`M+5MO2S?;!#D_'mQ2uQ?9O1O6Q:q!$-V%2V!s/~!s/H!&_Y&1gQ1g!s/$!/cA&1E!&=/-5`p+05_p!xi&5]p!2ZQ&1p!$e@&Yp!#KZ%2]p!2[g&ep!54o&!s:$Yp!4E?&Qp!#uY%!#8N7!#I/1!xe+!4Ev$Ip!4tR&AOOf|!wr&`!wr%x!wr+Y!&=Y,!u><fAf@f?p!u5+f>f=!+y%-p!tuTf6!'C_$!&PI+5`O1f1Q<`f0!&A2/1AQ26f1!#94%!#<>W3!to$!#xL$f0p+06!{2$!uW$!uf$<!%s-%!%tg'!#xy,!s'$?!s]$5_!&+=&g03kfS?<!$3s$5j!sJ&!7iI->!7BT$3!7UY'2[!s5&!#;M%!2[~,p+03!1N|$?=O2S?>Q1BQ?=!#6W+nO2S??!#;u,!s@$!#3G2!1OP%S?@O2S?A!se,mO2S?B!#<L-!#<IF!#4v&60!t'%2S?CO8!#=+I60!#qeB2p+06!&Pn+6!#5z,O!v&%D!#<f060O2S?EQ!s>$1q!tn,2!sZ%2S?F!#=M&64!vA9!,A?&2S?G!#=l1oO2S?HQ!s>$1rQ?F!#=mF!yd$!&Q]+5mQ1CQ?@!#=nj1!zk%!u`+1p!-KJ%?I!#>%36!&Qq36!&Qq%?!1Yu<?!1X\16!&Qq,S?KO!$,r%!wa,P!wa%L!w\,!z0$MO3S?!&cP3!2\c&!yV$!2\y$?O!s<3mO3S?P!s90oO3S?!8$3+DQ?OQ?PO2Q1HQ?GQ?HO2Q!t<2?Q!uB5!&RtY!sF2!0+m&!+GJe!s-$!y^&!,Cd6i3B2a0!s4$B!s<&!,p:,!s-$:p+01c!#;d~!#;dI!#;[K!#;V05\p!2o%&0p!2nc%5Xp!#co%2\p!4ph/!#Q90!#ub,!#;VN5Ep!#Q\5OOf{!#9p%_!#;[$w!#;['X!#;[6!u>8!#;^&!u8%!#;^6!txQ!#;^5_!#;^|6p!#D-'!#4x$4p!uZ'\p+05;!#;^3!#D[+!s'$>!#;^$^!&@u'!#;Y'i!sE&!#;Y6K!#;Y0K!#;Y:L!#3r$RO2S?SQ1BQ?RQ?!4tR-!#817!1ar&?TO2S?U!#8/+lO2S?V!#;LZ5o!t'%2S?W!#;LK5o!#;LG!6Wf+64!uu,N!uu%X!#:F$?HQ!s1$1qQ?I!#;,'3!uz9N!#;,+Y!se&?Q!s1$1r!se$!#:xI!6W~+5lQ1CQ?T!#:xo4Q?C!#:f4!6X$36!6X$%?Z!#:f<Z!#8J05!6X$,S?[!#:f'?DQ?EO3S?\!#:J>L!#:J%]!s<3mO3S?^!s90oO3S?_O!#:J,]Q?!2uS%?YQ??O2Q!t<2?_Q?ZQ?K!#:3~!#:3lp!#:,7p+01_!#9}~!#9}@!#9tK!#7W05[p!3%r%!%%4$kp!#9o%5Vp!/Rv%!3'0$!#SY0!#SJ1!#9oO!#vh$!#S|/OOfz!#8'%^!#9q$v!#9q'W!#9q6!u;=!#9t$!u8%!#9t6!txQ!#9t5^!#9t|5p!#Vw'!#3t$3p!u]'[p+05:!#9t3!#WL+!s'$!#O3$5]!#9t4h!sE&!#9t6J!#9t0J!#9t:K!#6}$`O2Q1BQ?`Q?!$Rh+!#9q9!,{E%S?aO2S?b!#9q+kO2S?c!#9q[n!t'%2S?d!#9qLn!#9qG4!#9q+3Q?=!#8{+=!#9b%C!#9b'2Q?A!sF&B!s1%1r!sF$!#9CI0!#9C+kQ1CQ?a!#9Co3Q?W!#9C40!#d-3o!#9C%e!#9C<!9I615n!#9C-f!#9C+XQ?HO3S?g!#9C>K!#9C%h!s<3mO3S?i!s90oO3S?jO!#9C,hQ?i!#9C%AQ?BO2Q!t<2?jQ?eQ?[!#9C~!#9Czp+01[!#9;~!#9;7!#92K!#6p05Zp!%&q%!3;j$jp!#9,%5Up!/eX%!3g1$bp!4/2&!s:$Vp!6wm-!#9,O5Cp!7OX/Bf}OOfy!#7A%]!#92$u!#92'V!#926!u;L!#956!t{Q!#955]!#95|4p!#i%'!#Y}%p!u`'Zp+059!#953!#iV+!s'$!#Lb$5\!#954g!sE&!#956I!#950I!#95:J!#95$!4bk%?kQ?cO!#95A!2Ff%S?lO2S?m!#95+jO2S?n!#95[m!t'%2S?o!#95Lm!#95G3!#95+2Q?R!#8m+R!#95%W!#95'1Q?U!sF&V!s1%1r!sF$!#95H5o!#95+jQ1CQ?l!#95o2Q?d!#v=4o!#953n!#95%p!#95<!$,82!'B8,S?q!#95+=Q??O3S?r!#95>J!#95%s!s<3mO3S?t!s90oO3S?uO!#95,sQ?t!#95%UQ?VO2Q!t<2?uQ?pQ?f!#95~!#95rp+02K!#9,~!#9,-!#8|K!#6b05Yp!#rV-1ip!#8w%5Tp!0-M%!#rV@1!$<P;!#8w:5Bp!#rV0f|OOfx!#70%!&fS%t!#8|'U!#8|6!u;Q!#9#4!t~Q!#9#5\!#9#|!~/$!#z}$!#X+%p!uc'Yp+058!#9#3!#{R+!s'$!#Km$5[!#9#4f!sE&!#9#,!v?$!#9&%H!#9&0H!#9&:I!#9&$v!#9&%vQ?nO!#9&A!sY&wO2S?xO2S?yQ?1!#8x[l!sy%2S?z!#8xLl!#8xG!'U\+61Q?`!#8X+`!#8x%d!#8x'0Q?b!sF&c!s1%1r!sF$!#8xI!'UI+5iQ1CQ?x!#8xo1Q?o!#8x4!'UK35!'UK%?!%~u<?!%}\2!'UK,S?!4jH+!#c~$3S?}!#8x>I!#8x%~!s<3mO3S@0!s90oO3S@1O!#8x,~Q@0!#8x%bQ?cO2Q!t<2@1Q?{Q?q!#8x~!#8xjp+01W!#8p~!#8gN!#6M0!$+'$!#ob'1hp!#6M%5Sp!0Bp%!#ob@!$yd$!#8bN5Ap!$B@2OOfw!#6p%[!#8g$s!#8g'T!#8g6!u;V!#8j2!u%Q!#8j5[!#8j|2p!$4d'!#WS%p!uf'Xp+057!#8j3!$59+!s'$!#KJ$5Z!#8j4!#9@$!#8j3X!#8j%G!#8j0G!#8j:HO1O1S@!}h$BQ@2Q?!}u,!#8j9!%P4$2S@3O2S@4Q>z!#8g[k!sv%2S@5!#8gLk!#8gG!7^q+60Q?k!#8G+k!#8g%o!#8g&5oQ?m!sF&n!s1%1r!sF$!#8gI!7^[+5hQ1CQ@3!#8go0Q?z!#8g4!7^]35!7^]%@6!#8g;@6!#8g1!7^],S@7!#8g+`Q?VO3S@8!#8g>H!#8g$@9!s<3mO3S@:!s90oO3S@;!yp+DQ@9Q@:!#8g%mQ?nO2Q!t<2@;Q@6Q?|!#8g~!#8gbp+01S!#8_x!#8VK!#6<05Wp!#nD-1gp!#6<%!%-/$!sD$!#nD?1Kp!#8QQ!$xd$!#nD&fzOOfv!#6Y%Z!#8S$r!#8S'S!#8S6!u8[!#8V0!u%Q!#8V5Z!#8V|!|{$!$F7$!#Vt%p!ui'Wp+056!#8V3!$Fd+!s'$!#Jy$5Y!#8V4d!sE&!#8V1W!#8V%F!#8V0F!#8V:!58#$@!4E>%@<Q>zO!#8VA!sY&=O2S@>O2S@?!$MV$!#8YXj!sy%2S@@!#8YLj!#8YG0!$Sg+oQ?v!#89+v!#8Y%z!#8Y'nQ?y!sF&1!s1%1r!sF$!#8YIl!#8Y+gQ1CQ@>!#8Yn5oQ@5!#8Y4l!#8Y3k!#8Y%A!#8Y<A!#8Y1j!#8Y-!4CY+!#b@$3S@C!#8Y>G!#8Y%D!s<3mO3S@E!s90oO3S@FO!#8Y,DQ@!4EF%!#Pu&!t<2@FQ@AQ@7!#8Y~!#8YZp+01O!#8Qo!#8HK!#6105Vp!#kE-1fp!#61%!%A:$!sD$!#mZ?1Jp!#8CQ5?p!#mZ,fyOOfu!#6K%!'ek%q!#8H'R!#8H6!u8`!#8K-!u+Q!#8K5Y!#8K|!~w$!$WW$!#VG%p!ul'Vp+055!#8K3!$X++!s'$!#JZ$5X!#8K4c!sE&!#8K1V!#8K%E!#8K0E!#8K:!4Nb$@G!#8K%GQ>!0Rw-!#8K7!3Mz%S@HO2S@IQ>t!#8H[i!sv%2S@J!#8HLi!#8HF5o!#8H+nQ@2!#8$'!#L^$qQ@5!#8H'mQ@4!sF%>z!s1%1r!sF$!#8HIk!#8H+fQ1CQ@H!#8HonQ@@!#8H4k!#8H3j!#8H%!9]L<@KQ?!%TL'!#aD%3S@L!#8->F!#8-%M!s<3mO3S@N!s90oO3S@!%GC+DQ@MQ@N!#8-$!#P<&!t<2@OQ@KQ@B!#8-~!#8-Rp+01!#l|g!#7uK!#5^05Up!#j>-1!~w$Qp!%Ra&!sD$!#lS?1Ip!#7pQ5>p!#lS,fxOOft!#5u%!'xX%p!#7u'Q!#7u6!u8e!#7x+!u/Q!#7x5X!#7x{2op!$hL'!#UX%p!uo'Up+054!#7x3!$hy+!s'$!#I|%W!#7x4b!sE&!#7x1U!#7x%D!#7x0D!#7x:E!#7x$P!#7x%P!$u+0!#7x7!sY&QO2S@RO2S@S!$uQ1!#7{Oh!sy%2S@TO8Q!$u^B2p!$u^1Q@<O2S@U!#76&<!#7V%@!#7V'lQ@?!#7V%{!s1%1r!sF$!#7VI!$uK1Q@R!#7VomQ@J!#7V$!$tn'!$tI&!#_L%3S@V!#6r>E!#6r%W!s<3mO3S@X!s90oO3S@YO!#6r,WQ@!5y9%!#NU&!t<2@YQ!$t_JO!#6iyp+01G!#6a]!#6XK!#4A05Tp!66,/dp!#4A%!%em$!sD$!#jD?1Hp!#6SQ5=p!%?Q/OOfs!#4U%W!#6X$o!#6X'P!#6X6!u8j!#6[&!u2Q!#6[5W!#6[|np!$w|+!#SZ$p!ur'Tp+053!#6[3!%11+!s'$!#H4%V!#6[4a!sE&!#6[1T!#6[%C!#6[0C!#6[:!&[6$@Z!#6[%ZQ>!#|>C!sY&[O2S@\O2S@]!%7o$!#6[Xg!sy%2S@^!#GXLg!#GXG!8c'+5lQ@GO2S@_!#6c&G!#7'%J!#7''kQ@I!#7'%t!s1$S@`Q1r!sI$!#7-I!8bs+5dQ1CQ@\!#7-olQ@T!#G^4!8bu35!8bu%@a!#G^<!%N>2!8bu,S@b!#Gx'!#^z$3S@c!#8+>D!#8+%d!s<3mO3S@e!s90oO3S@fO!#8+,dQ@e!#8+%!#N9%!t<2@fQ@aQ>~!#Gx~!#GxBp+01C!#8,T!#7|K!#5e05Sp!#gX-!%'O$!$~<'2!sD$!#ij?!&5L$!#7wN!%vn$!&5o%OOfr!#5s%!+P<%n!#7y'O!#7y6!u5o!#7|$!u2Q!#7|5V!#7||mp!%AU'!#S6%p!uu'Sp+052!#7|3!%B&+!s'$!#H8%U!#7|4`!sE&!#7|1S!#7|%B!#7|0B!#7|:C!#7I$!6&\%@gQ>oO!#7|A!+I6%S@hO2S@iQ>l!#7y[f!sv%2S@j!#7yLf!#7yGl!#7y+kQ@PO2S@k!#7Y&P!#7y%T!#7y'jQ@SO2S@l!sI$n!s4&mQ1r!sL$!#7|$S@n!#8#Ch!#8#+cQ1CQ@h!#8#okQ@^!#8#4h!#8#3g!#8#%!/38<@oQ>v!#7e+GQ>{O3S@p!#7e>!50'%@q!s<3mO3S@r!s90oO3S@!2#Y+DQ@qQ@r!#7e%!#M{%!t<2@sQ@oQ@b!#7e~!#7e:f~!#7ZK!#7QK!#5=05Rp!#fa-1!{2$!$z/'2!sD$!#hs?1Fp!#7LQ5;p!#hs&fuOOfq!#5H%!+bs%m!#7Q'N!#7Q6!u5~!u5K!#7T5U!#7T|lp!%Q~'!#S4%p!ux'Rp+051!#7T3!sS%!s'+!#I1%T!#7T4_!sE&!#7T1R!#7T%A!#7T0A!#7T:B!#7T$t!#7T%tQ!%^R/!#7T7!sY&uO2S@vO2S@w!%^w1!#7WOe!sy%2S@xO8Q!%_+B!v3$!%_+-Q@ZO2S@y!#6d&!s4$zQ1qQ@^O1S@{!sO&iQ@]O2S@|!sO$o!s4&}Q1r!sO&~!#H6I!%_$1Q@v!#75ojQ@j!#X>%!%^K&!%]~&!#\m%3SA0!#6Q>B!#6Q$A1!s<3mO3SA2!s90oO3SA!%z|+DQA1QA2!#6Q%!#Mq%!t<2A3Q!%^<JO!#6Hafz!#6@B!#67K!#3{05Qp!%H'3!$vJ+2!sD$!#g5?1Ep!#62Q5:p!#g5&ftOOfp!#4'%T!#67$l!#67'M!#676!u5~!u5Q!#6:2T!#6:|kp!%a5+!#R@$p!u{'Qp+050!#6:3!sS%!s'+!#GG%S!#6:4^!sE&!#6:1Q!#6:%@!#6:0@!#6::AO1O1SA4!#6:$A4Q>!9_5-!#6:7!sY&5O2SA6O2SA7Q>_!#6:[d!sy%2SA8!#FkLd!#FkG!,OZ+5iQ@gO2SA9!#69&!s4$:Q1qQ@jO1SA;!sO&hQ@iO2SA<!sO$l!s4&=Q1r!sO&>!#6bI!,OY+5aQ1CQA6!#6boiQ@x!#Fq4!,O[35!,O[%A?!#Fq;A?!sT$!#Wr+!,O[,SA@!#G3+ZQ>nO3SAA!#7`>A!#7`%B!s<3mO3SAC!s90oO3SA!;Lm+DQABQAC!#7`%!#MX%!t<2A!t~$>r!#G3~!#G3&fv!#7a9!#7XK!#5D05Pp!%D$3!$tm+2!sD$!#h5?1Dp!#5DQ59p!&;>+OOfo!#5I%!,9~%k!#7X'L!#7X6!u5~!u5S!#7X0S!#7X|jp!&'g'!#Qq%p!u{'Pp+04o!#7X3!sS%!s'+!#GK%R!#7X4]!sE&!#7X1P!#7X%?!#7X0?!#7X:@!#6}$E!#7X%EQ>!%=1+!#7X9!sY&FO2SAGO2SAH!&2w$!#7XXc!sy%2SAI!#7XLc!#7XGi!#7X+hQ@tO2SAJ!#7/&tO!#WE$x!#WE'gQ@w!#h@%e!s1%1r!sF$!#W?%AK!#7LCe!#7L+`Q1CQAG!#7LohQA8!#7L4e!#7L3d!#7L%!,<'<A!,:j15c!#7L-!3sX'!#]B%3SA!%WP?@!#7L%O!s<3mO3SAP!s90!st$!%WP-AOQA!%WP%!#MM&!t<2AQQALQA@!#7L~fr!#7D0!#7;K!#5#05Op!%AG3!$s%+2!sD$!#gL?1Cp!#5#Q58!&v=&OOfn!#5%%!,LU%j!#78'K!#786!u2~!u2R!#75-R!#75|ip!&;q'!#Qq%p!ux'Op+04n!#753!sS%!s''!#HF&Q!#754\!sE&!#751O!#75%>!#750>!#75:?!#6Z$R!#75%RQ>`O!#75A!sY&SO2SATO2SAUQ>]!#75[b!sy%2SAV!#75Lb!#75Gh!#75+gQA!$@a&e!s1%1qQA8!#72'fQA7!sF&_!s1%1r!sF$!#GUId!#7/+_Q1CQA!%T5o5gQA!%gu45d!#7/3c!#7/%W!#7/<WQ>g!#6m+tQ>lO3SAX!#6m>?!#6m%Y!s<3mO3SAZ!s90oO3SA[O!#6m,YQAZ!#6m$!#N$&!t<2A[QAWQAM!#6mvfnQ:q!#6\M!#4K05Np!%>q3!$ps+2!sD$!#dH?1Bp!#4KNp+057!#fW$fqOOSA\fm!#4S%Q!#6_$i!#6_'J!#6_0A\!#4~'Q!#4~|h!#4L'n!#P5%p!vN'Np+04m!#4~2!&JA,np!#El+P!#4~4[!sE&!#4~1N!#4~%=!#4~0=!#4~:>!#4K$!8:O%A]Q>!;tq3!#4~2>!#uQ%A^O2SA_!&V_1!#4{Oa!sv%2SA`O8Q!&VlB2p!&Vl1QAEO2SAa!#46&E!#4V%!%b+'5eQAH!#4V%`!s1%1r!sF$!#4VI!&VY1QA^!#4VofQA!9w5%!&U|'!&UW&!#Z;%3SAb!#3r>>!#3r%c!s<3mO3SAd!s90oO3SA!#[6+DQAcQAd!#3r%!#JB%!t<2AeQ!&UmJO!#3iAfjQ:q!#3XD!#3S05Mp!%9M3!$ku+2!sD$!#ai?1Ap!#3SNp+056!#cx$fpOOSAffl!#3,%!,xA%h!#3X'I!#3X1!sQ0!#3Xzg!~~+m!#LA%p!vN'Mp+04l!#3X3!&c1+m!#B7,O!#3X4Z!sE&!#3X1M!#3X%<!#3X0<!#3X:=!#3X$!$&'%Ag!~~$!#3X@!sY&hO2SAiO2SAjQ>P!#3[[`!sy%2SAk!#AXL`!#AXG!-EO+5eQARO2SAl!#3c&!%J>%AV!#4''dQA!%J>%>]!s1%1r!sF$!#4'I!-E?+5]Q1CQAi!#4'oeQA`!#A[4!-EA35!-EA%A!+^[<A!+]B2!-EA,SAnO!#Au&!#Wd$3SAo!#5%>=!#5%%p!s<3mO3SAq!s90oO3SArO!#5%,pQAq!#5%%!#H6%!t<2ArQAmQ>c!#AufQ!&=|%:q!#4~;!#4y05Lp!%5d3!$hP+2!sD$!#_7?1@p!#4yNp+055!'0|&OOSAsfk!#4S%!-0o%g!#4~'H!#4~1!sQ:!#5'6!sD&!#50_f!#4Q'l!#JB%p!vX'Lp+04k!#503!&wc+!s'$!#BA%N!#504Y!sE&!#501L!#50%;!#500;!#50:!<VU$A!$#_%AtQ>!7\T-!#507<!#Ab&uO2SAv!&~@$!#5,X_!sv%2SAw!#5,L_!#5,Ge!#5,+dQA]!#4b+]!#5&%`!#5&'cQA_!sF&V!s1%1r!sF$!#_k&x!#5,Ca!#5,+\Q1CQAu!#5,odQAk!#5,4!5ow$SAy!#50-`!#50%z!#50<z!#501_!#50-{!#50+RQ>`O3SA|!#50><!#50%}!s<3mO3SA~!s90oO3SB0O!#50,}QA~!#50%!#HC%!t<2B0QAzQAn!#50^p+02GQ:F!#4u%?9Q?9!~D/!8{[$B!~G_ep!&Ye-2Gp!$t<&!%Uv'4jO@SB2!~M2!&Z@+!&ZE'!sc%M!~P$SB3!~S0X!sK,O4SB!~Y1K!~Y&:!x7$B5!~\,:!~\2?6!~M%?6!}s$O2SB6!~P0?8O2Q>OO2SB7!~9PQ?!%?`M^O8O3SB8!~&>p!49{%5d!~,,cQAgO2SB9!}h'g!~0&k!~0+bQAj!~0&P!s1%1r!sF$!#@4:SB:!~0+!wJ+`!~3,[!vU$8!~3%SB;!~6dp!&e8%5cQAw!~95`!~9%B<!~9/_!~9%B!54K<B=Q>X!}w,]Q>]O3SB>!}w?;!}w%B?!s<3mO3SB@!s90!}w$!9$E+DQB?QB!6Q>%!#F_&!t<2BAQB=QA{!}w?SBBO2SBCO2SBDO2SBEO2SBFO2SBGO2SBHO2SBIO2SBJO2SBKO2SBLO2SBMO2Q4c!~3%O2Q:FQB1QBMg03m=!#@S$FQB2QBLQ:F!}~&!}^F7!|e/5KQ=`O3SBN!s<$!+a_=!5b?%B!+a\&c!#3j$!+OL5l!+OL/2eO2SBO!sT+!+=x4l!+=x/!sV%P!+={-BOO!+=o:lO1O2SBQ!+=r+cO2SBRO2SB!8QM,f`Q2J!4^%,p!-@&%BTQ1@!v-0L!v-&U!v-8!9LW%!uy&d!uy<mO1!6as$!ui:m!ui1f!+@c/f0O2SBV!uh:mO!+@Y/d!#57$W!ub,i3C1l!ts$CQ2J!3_#,!uk+XQ2vQ1AQ!u[:!vC/kO2SBY!ukL!sa/jO2SBZ!u{A!vC$!xV,ZO2SB[Q!uD/!u?&:FQ!za;BZ!zU2SB\!zX>BTO3SB]!zL@BXO3SB^!th-TO2SB_QBSO2SB`O2SBaO2SBbO2fW!tk$\QBbfS!s1$]QBafO!s1$^QB`fKfJO4!s$%QBPp+02YO6QBOp+02]O6O4!sQ$3QBKf_!s1$4QBJg03nOp!'#v&!&oQ0!~79p!$yG&ap!$Xv&^p!#bU&Xp!':M&^p+04]g03oo!y+,!t$$!1X\'!sm%^O2SBc!sw,O3Q!&cm%g041@!tj:!teL]!tj'!te/p!#ho-4Pg042aSBd!wO$!{t$2<QBXO2SBeQ53O2SBf!7M21BeO1SBgQ!9Z_+Bh!7Kn&O2!7M48BfQBh!7M4JBeQBg!7M4%BgO2!9]T-55!7M-4Q4jQB`Q1B!tl$_O1SBi!tz'QO1SBj!s1$RO1SB!||$lO2SBm!tx:_QBi!tK'iO2QBSQBl!u1LQQBj!sd'jO2QBRQBk!s7'kO2OBO<fJO4SBnQBm!7Tl/B[O1SBo!sv$!7DE$Bp!7TX-Bo!7TX,Bq!7TX@BpQ!7T$0BoO1SBr!7TXgBoQBr!uK'r!#>m'!s=$!7TXC4ZO4SBsQBq!7TX<4k!#6r$t!7TX3Bu!zL3tO1SBv!7TX$Bw!y/'O2SBx!xP:uQBw!x?LtQBv!ua'v!7TXM4]O4SByQBx!7KN&!7S\&ASO2SBzO1SB{!#Gv%2CQ!s7%|O2SB}!7Kz7!#:-'jO2SB~O1SC0!se-~!uj$C1!7UWA!-#$$SC2O!9Mo,C!+7G$!7TV&!#7x/5!7Um$C3!sW03O1SC4!9Nw5p+054!t1%5!sX05O1SC6!9N}$!&r7'YO2SC7!9O2-C7!7U+95[O2SC8!9eY743LSC!3t6%!6;[%!%dF%!6;2$SC:!7/B$!t2&:!s1+8hO2SC;!s4'b!sj3J!sj-<!6;y%!#Et/!9fx$4!ug$=Q!9fm'4!$SC%1!5tS$SC!#FR%SC!5TM%SC@!9f8%!9f`$42!9f`+!|z$OSCA!9fZ/!sn%!%=&+!sI$C!7Qa0>p+03L!sQ$!s\%!s6$O2QCB!vp+p+03N!1{E$!uA1!v`2,2dxp+061!#ZL$!u{&D!vg0DO2Q!v\;!sf'3!sf0E!vc6f3Q5MO1SCFQ5Ef6!s3&GQC?!#4N0XQ5OQ8PQ8QQ1!7S5&8UQ!7SM&1SCHO2SCI!sG'VQ8WO3O3Q!7SK0SCJQ!7SN5!s1&!s+%!7Z|$f4!s<0!7Sp$4O2SCKf4!sK'O4!s2/O4f3!s4/!7T>^Q8J!7[H,N!7OH&;O1SC!&]U&CM!7T63!t7W!7TS&CMO3Q5gQ8[!7U5O!sf+8J!sf2O8!7U2H!s+$ci3D4__x4pB013DQ!xl0Bf1f!{>'Vf1f4O2!s6-!s2$f4!yo1!|4$!7UA/pB113Df0Q4z!#7W'!#?A&!+F<$!#6+0!,/L$1fCfDO6!u+$Ti3E!9h<%7pB213Ei3F!s7&5!s7$Fp!7V'73Fi3G!sO&!sq$3G!sf'H!s=&8!s7$Hi3I!s7&9!s7$Ii3J5cstr!s]%Ji3K!s5$!t=%Kp!7W0Wi3L4HBD0!sj$!3|$$!'l9$\OGO7p!5xo%5Rp!,pd%24p+01oOHQ:FQB5QBIp+01kQB5eQ:F!#[n,BHp!20L$!s8'!sF$B6QBGp+035!s4$7QBF!:-9-Q?7O2Q2;Q1B!:-155\!+Ja$!y;$2Q!#Aq$!#?%$!#<P-B{Q!#<&6C0Q!#;]6!t$%eO2SCN!#:H/N!#;S,!x|13!#:w$O!sU0OO1SCP!#<,;!9\,$CQ!sZ0Q!#<^-!tV$gO2SCR!sK0R!#='/!#<O-6!tV%SO1SCT!sX-S!t:%UQ5>Q!#;q%SCV!#7S&8!#<H:]O2SCW!7jN6CXQC9Q!#;@%SCY!sq'<!#8F=!&jz%!6Pt/!s{1ZQC=QC@QCAQ!#:_7!#:<$SC[!#:b+N!#:b4P!#:b5SC\!u#$!#9\$SC]!u#'E!#:GE5!#:G,!sf&^!t,3_QCFQ5EQ!#:<1!#9H4!#9C5!s6+Y!#8q0f2!#9A,1!s2,!#91_5\!7mS09Q!9r:$O2SC`!#9%p`O3Q!7g878K!#8LP!#8;-!'@F$!#Jx&1V!#8K$f2O3Q1B!#8<$!#88@f0!+Vo'3TO1!#3W064O2!s8-!#tI+!sP$O2O1p!0hV&LO5!t~$TpB213Ep!#80?p!#7},!s+$Hp!#7g%M5cstr!#8/$Mi3N!s5$!#97$N!s+$Jp!#7s]!sb$L!#6I&8O2g044=SCaQ!#6Y%O6QB7!#7/$8QBEQ2J!#jz'!&h,%12!#kk&XQ14Q1Y!s8$3f!:=G-9!#?i&!s+/N!yp$SCbO1SC!09%$!s$0SCdO4!s|2p,2dwQAwO1SCe!t/4!s%-4e!sw7f!sw8p!sw&gQ!sG:h!sG&h!sG;b!sG&i!sG&UQ14O1SCjO3SCkO3SClO3SCm!=@%$!se4!vj$_O1QCdO4SCn!uk7!sI+fO4SCo!u=7!sI1p!u?7!sI1q!uA7!sI/QCj!=MI%3O3SCrO3i3O1gpB013O!xz,w!xz:!u@4f0!tH&sQ!v'&Cr!#aX%!su-p!suC!uu+CsQCl!tl%!sp8h!spMp!sy-k!ui'!s{8b!s{Vq!t+-!vq-!t-/4c!|S5!|w0!{u;!sF+!{D:!sFBh!sFBb!sF0!u4/O!v,%Q?5O1SCtf0!:K%$h!s7&uf!:K:%p!s7&vf5!s7%w!s7&wf9!s7%s!s7&xf=O6QB8!#3w$:QBD!#wEHB9!+h7'!$:]$!+h7'!s5&!#wC&!#7_'AhO2SCyO1SCz!+h1,!sd'<!s5/!#wa-!+h1+!th?Jp!$7x$!$'E5fF!sY9Kp!$:p&Al!uC,?!uC1?!uC-dQB|!u0/?!u01?!u07!tF6Lp!$I=&Aa!tF,@!tF1@!tF-e!vc-F!+kh1!s^'<!s5/f2!tS/!vU?Np+05iQ!$ga6f0!sP71pQAJ!u+,B!u+1B!u+-g!u+,@u!u+3B!u+1!s5$f4!u+%Q:q!t~<Qp!%QO$!%Az3f5!s],!sT+Pp!%3A&@yQ@zQ@{Q@|Q@}Q@~f6!#~[-f1Q2JQ3sp+03CQ3s!si=!ua$f!8=+$!sr%!u;$!s8%f6f2O8O4i3P1d!wC$P!#dg&!#J62!'1B$C{!#u-854!#D,$|!sB$4p!&yg%C}O2SC~!#SP$2CQC{O1SD0!#e5%C|O1SD1!s1$}O1SD2O2SD3O2SD!:JI9C{QD0!#d`%D0O2QC~QD3!#eFJC|QD!8:x&D1O2QC}QD2!s7'2!#j_%RO4QD4!8@J?!-cq%1SD5Q2!#jp'D6!#jp-D5!#jp,D7!#jp@D6!#j@1D5O1SD8!#jpgD5QD8!u\'8!#Fv'!s=$!#jpDbO4QD7!#jm+CO!#jV3D9!#jV-CP!#jN$D:Q2!#jN'D;!x?9D9QD:!x-LO!t'$!u?$CP!#jNNeO4QD;!#jK2@=O2SD!:O,/D<O1SD=O2!#jE?6!zg$>!s_0>!#SX&!#j?>:!|S$D?!s`0?O!#j?<!v\&@!sW0@!#Tk;<!t-%A!sU0!-4:$!#j9-aO2SDB!#j9-D!8@?:5cO!::E7!#j14P!#R?'SDC!#fH-DC!#U$@R!#Rx1DD!t:3!#U$?T!#ha1T!#T}4V!#haM9O1!u?-E!u?0!#U@F;!sf-!#lC6!#U:-8^Q8_f0!$F/+!;7f%!&vs%6;!,%T,!sB%p+03SO!88M,!#PDZp!#O~j!#3S$!tt+!8`9$A:!8[-'!s@+D!uR%3!#;b31pQ@kf0!#='+!,<7$@lQ@m!#<`+!s;$f7f3!#;K'I!#`s/@[O2SDFQ2!:h+&!#=k$jQ!#=k+QO2SDG!|`%H!sF-f0O1!$54&2!#8^&!sE%i!|P$F!sZ%I!$10%3Q@\O2Q!#R`$@[!7th$!#6R$IQ@|O3SDJeQDJ!ux&DH!ul0Rp!%kA&@_!v<,F!#?~0!s5$f0Q@`!ux,!s:%8f4!ux4DG!um,!#@@'!&7O$DKQ2!#cv0f!#WE%!ul3!#>58!#bu$DLQ29QC3!#=t+mO2SDMO2SDN!#=t'DLO1SDOQ1VQC4!s7$MO1SDPO2SD!wB$R!#8S9LQDO!#:?&OO2QDNQDQ!#8dK3QC4!#8d&4O2QDMQD!#8u&DP!#=l%TO4QDR!#=l+C6Q!#=P,S!#=P-C6!#=P-T!#=PAS!#<x1C6O1SDU!#=PgC6QDU!u@'U!#=P'!s=$!#=PDdO4QDT!$%?<!-Wu$SDV!#=g4W!$%?1DVO1SDX!#=o%YQ!#=o,Z!xB:WQDY!x1KDVQDX!u^'X!#=oNgO4QDZ!#=o2?wO2SD[!#;L/[!#;L$!#=l>4O2SD\!s\0\O!#=l7!|X%oO2SD]!sV0]!#=1,!w31=!w3%^!sU0^O!#>9<A!v~%_!sW0_!sW/3!#|1$2SD`!sK0`O!#>^:@!tS%a!sU0aO!#>^2eO2SDb!#>^/b!#>^:g!#>^JT!#;]'SDc!#<E/c!#>^@VO!#>^1d!#>^OX!#>^1X!#>^4Z!#>^M=!#>^/e!u?0e!#>^E?!#>^U2!#gr3!,aS&!#hH0>O!7LD%!sK-!v`%!#>pjM!s+$!#g|r@R!#<=+Q!#<=,!u@+!#>P%mO3SDfeQDf!#<I&KQ!#<I-Sp!&8i&@U!#<I+G!#<I0!,VW%V!#?c$D=O2f0!#<S+!sD$f9f5!#<S+f3Q@`f0!#}:%wQ@l!s3/z!s3,!xR$Q@jO1p,6DX!,&1&!%rM&O6!tx,Op!%Qv&A9QA:QA;QA<QA=QA>f5f1O8O4eO4O4i3Q2HQpB013Qi3R2q!#\H$Rf1f0O2n201100001!+'|$!$1W'wi3S2q!,_p$S!sR=Q:FQB;QBCg04!:#h$GQ!$Cz-p+05[!v7&;!ya$1fO7Q:qQ16QBBg0468SDgg046VSDhQ4@!sP&Q4A!#R~$iQ:F!$VAUQDip!$Fg&bQ?5O>SDjQ1AQ>S!+dk&6QDgQ!tB+=!tB&SDkO!'s9$!|c/SDl!$OL&6QDiQ2gO3SDmQ!+f[&!$uK%3SD!$_q/SDoQ!$VN1:!$VN$Dp!s<3!zY$q!s90oO3SDr!#6p$s!so&DpQDqO2SDtQ1HQ!$h-%SDuQ!tH3vQDrQ!+g$&SDwO2SDxO2SDyO2SDzO2!#[F+;Q3!t,%!#bN1d!s%$!#bN'!#`&'1ZO2SD{!,5+/e!w`&sQA!;2l/!s5&SD|!s8&p!s8+}!s8&h!s8+~!s8&b!s8'E0!,5-&f2!s|$4=!s2->!s2+!z`$!;H|Ap+02H!t|&c!t|,w!t|&QCeO1SE!s1%gO1SE2!s1$hO1SE3!s1$iO1SE4O6f0!;4H'!#G&%2!yh6<!{++!$]/$E5!$]Z'Q4@f!u8$!7Y9,!#fq%P!#uT9!wdE!wW6f2O1QD|QD}QD~Q!vk,p!%1}'E6!,8v'!s8'7!,8y'!s8'8!v}Wf0O1QE1QE2QE3QE4O6!v3%!;7z'!$p:%2O2Q!v91!}E-!v<+SE!'xK&!#rq:!v?X!w,+!>>|$E:!vS+!vP,E6QE7Q!u{Yp!#vw,O1SE;!v7+!v4G!ui6p!uib!uX$!vZ+!ul&<!ul+!uid!uX$p!#yB,O1SE=!ul+!uiWh!uie!uX$!v]+!ul&>!ul'!uie!uX$p!#{e,O1SE?!ul+!uiTb!uih!uX$!v`+!846$!ui%!uff!uU$p!#~,,!t'%0!,C^%!ucE:F!uNBI!#t2'!,Gi3!;ES-5!;ES25!;ES25!;ES25!;ES2!s7%!#5t-!#wI$!#5q'!s5&!%4_/!vX;SE@!v[3G!u-&!;]o-5^!u-3^!u-3^!u-3^!u-3!#I<$!w7$;O5SEA!w:-!9$H$EBO2SEC!#@I+!#:&$D!#6o2<!#6o3EQ:FQE@QEBfB!s1$!t'2!26N$6O4O4QED!$rK&!#;M%!{_$1!>X8&6f1!#Ai$E!0=7%SEGQ2h!sT,1!sT&SE!<%f%SEIQE!0'B$6f2!sc$!s?%g0473SEJf0O1f!87\$0!s#$!#Eg$000i3T1b!y{$TQ16QEGpB113Tf0QDkf1!#=A+k!s|$!#VT&!u1+h!#Fl$SEK!sF%!vF'f2f1O3SELO1SE!%M`%SEN!sF,1f0O3SEOO1!sq,2f!wJ$P!ut&Q!s]'RQEQ!s`,3f2O3SES!wB'g047T!tU'T!u\9!z+$!;HB%!u:&E!8$D$B!s+$0f0!xH&?!xH$f1O3!xb3?!xb+f0i3U3Hb'pB213!#O4$w!s21013U!%/t$ECQEEO2eQ!$&m$Q!$&c$Q!$&Y$Q!$&O$Q!$&E$p,2dxQ?5!#L?1^!yY%2O6QDjeQ:FQDlQDz!#Hk&!y`$EGQEIQEF!y;,!#B$&!vC%Q!xr&0!v<;!xm&I!xm,!#Bx&>!#Ib&EU!xm,ENQERQEM!x',3!+X-$!z9+QET!t<=!wR3R!wR>p!'T7%40f2O1!8}U&212wO!;7+$wi3V3Hbt!u=$Vi3W2Hf!s2$W!vJ$oQDyQ!#KD%!}+5!{<%!}+&!vN,SEV!s<&0!}O-!}3'!z^%!,3-%QE!%X++g0485!|{=!w/-V!w/+EU!$@l'6QE!,`+$!|v3E!5X?$QE!&qS%SEXQEO!sC'P!~l&!#L,%QEYQES!t_,W!|'%!|$>!;OM%!wT'X!wN$H!s+$2!wT+@!|$,!{}/!s=%O3p+034f0Q!%Zr&Q!8Mv85eO!#IB+!sD$!%2Z$!7ut15cO!/^6/f4QALg0497SEZ!s~8f!s~-SE[!t%>!7vw/SE\p+044f0O1O3i3X2Hc!wm$X!y5$AMg049QSE]QE[QE\Q2J!s}+!sj&!s6,!t@8!%;\$!t='i3Y3in!#6o$YQ4c!ss3O2SE^!ts$f0O6!$9@%!tY$!x'-2!s-$11!#Lv%!#42=X!#48$!{n$sQDxp+02m!#SR&6p!%Fw$FO3Q>R!wv;!8%9/B<O2p+05VQ>TQ!wO:`!wO0_QAyp+03n!w#'Z2H!uu%Z!w#$B<QE]Q!sM$!9QN&!s@%!uf50000!%&e$DvQDwQDtQDup+02nf1Q38!#tJ+Ai!$V?%H!$V?6^!$V?-f0QCy!#^J%Ah!#[{$HQCz!sX0]!sX%f0i3[3Hlt!w,$[!#Bz%[i3\3Hok!s3$\QDrQ>T!w,$f1!un+!#rL/BYO2SE`!%#W9!7i;$Ea!#jE'5eO2SEbO2SEcO!#rY&E`O1SEd!#mE%EaO1SEe!s1$bO1SEfO2SEgO2SEh!#mE8E`QEd!#lp%EdO2QEcQEg!#mVJEaQEe!sd'eO2QEbQEf!s7'f!#ra%LO4QEh!$1O?4lO!$1O$EiQ!#r}+Ej!#r}-Ei!#r},Ek!#r}@Ej!#rM1EiO1SEl!#r}gEiQEl!u\'l!#7Y%3!s=%!#r}D\O4QEk!$u>=mO2O2SEm!#r}3En!#r}1EmO1SEo!#r}$EpQ!#r}+Eq!x^:nQEp!xMLmQEo!u^'o!#r}N_O4QEq!$u;35O2SErO!#ok,ErO!#r}B5lO2SEs!s\0sO1!$1kD!$sy$Et!s`0tO!#rX<8!vY%u!sW0u!sW$CTQCUQCVQCXQCYQ!$]E=C[QC\QC]Q!$[^0!;D<qQ5aQ63!$ZM-a!$YLG!;Co+Q1|!#IM$HQ!;S[$!#>f$!$Y',`f!;Cv$!$/<&4O2SE!:an$QEvp+05nO!9HH,!$/8~!$/8F!#?u%!#>%8^!#<j-!sK%!uR+!8sL$!>}Q4!+Zb,!s@$B!#S`%!88=%!9LH$!#7?%!sD,eQ>!/Gz$5!0XX'!#TI%!&T-$hQ1pp!$F4$^Q1qp+05!;nJ$5fQ>_Q1r!s8-`p!%Ph%4!=et$p!&eI&hQ1uf!$aG$!<oW5!&f6,jp!&F[&ff!s`$5O;Q!>rR:|!y,$}!t7&:!8GO$Q1!5o3'56!>rD0!+tk%!#Du%12112!#<<$!>r-2!tX$Q1JO4Q!>qz'!#wK$!7LZ+f6O2SEwO!6<=%5hQEw!u3$O3O2!5s#,!$/@$!8}2,5iO!8}215iO1O1f7Q>t!sc$3sQ!8Nv'0!v>$O!8Nv+p!3Ha'!8N|756!5p;$5!7a,%!$GW%ExQ!%Nv$!$Q`$[p!'X18!&mW6!&,C6!+\CT!&]1Q!7xH$5:!8N|356QE!vR$!u97!u&,!tZU7!43p-!'XZ$!7qs$!'GA$mO!3ko%5!7qp$57!$$i+!?->$3z!#Ao$HQ!9H^%5lO!7we$5:Q1!7we7p+03!7bX;!tZ'!'}R$!2E8$!'kr$oO3SEyp+03!7by-Ey!to&j!3m`&3!7b|'!{L$?!s+$!8NE$!#F{%!9p&2f:!4Y5$!{G$!75i$5n!9hj05m!zk$;Q?!9oQ$!;^U'!sm/<!sm%SO2!8OW1f!4XO$60!{60Lp+03KO4f5!#Vy$!+r40f!2{Y'!u'$1VQ?X!#}L+!+Z^%!sQ&!/Ps$!#Pm$7Zp!+o,$Q7Zf!:[R%!#Of,P!#Ic%!#J^964!#OVDfBO!8KF;p!$EH%1SE!>[^&CO!9k}1!#xk/PQ2!9kb'!s6&!9kd7!t%-!#s|$!#;6&!vC/!tQ+S!tQ%!>Ie&DO2SE|!tT3!tA'QQ2!8I]966!v+0HQ1CQE!&oG&!v76F!#Qa0!'|M/!tD'BQ3zf<!ts$Q3}!s0$67!x-%!8I_&E{!$/E:6O!$/E3!$215S!sJ4!sD%!8Ia/66O1QE|!tM%3Q8j!ta%21QE|QE{!}/%7!-'}-!6JN15!6o#%=p+03TQ3}!s0$6!6o&1p!&$`$O2QE}!vU-f!/%6,i3]4HnilpB113]i3^2ZC!s2$^pB112!8`k$f!s+$g!s+$i!s+$k!s+$o!s+$p!s+$ri3_2B!sD$3_i3`2DW!s2$`i3a2Hn!s2$!$sj$s!s+$!;oA$Li3b3HCR!sE$bi3c2BS!s2$ci3d3HIP!s3$di3e2HB!s2$ei3f2HH!s2$fi3g3Hov!s3$gi3h4Hinb!s4$!#mS$!#@O'!#V2-~!#@X5!#WG+!#@^7eQE~!#7@$d!#@W-dQ>]!#@n'!#@W0!&+N'p+05fQE~!#@W%!80U$5eQ>`!#@W%!s8&!+o#$!#@W03!sk&u!te+!#@]:!&o?+ip!&O`&!,H@'p+054!#@cK9!#@c45!#@c]iQE~!#@c9E~!#@Y'gQE~!u/$!#@Y22!#@Y2h!#@Y3!-Kz$!x/'>n!#@_8j!#@_1Fp+03E!#@_85!#@_%!8#v%!%N,%F!6{{$!#@_&!#@Z~!#@Zbp+05:!#@_%9!#@_45QF!v2$!u97!u&,!tZU6!#@_/!va$!:`E$!'P$$l!#@_'g!zS%6QC7!#@U,G!#@U'k!#@U&9!#@U=H!#@UC!u[$!/1@$!#B=$nO3SF!t:$!8%Z-F1!te&i!#@U'I!#@UR!}X+4SF2O2SF3QE~!#@Z6lO1O1SF!#:J'Q?1!#;#&F3!#@N'F!u&%!zp0Kp+03J!#@A,!+vt&E~!#@:1=!#@:+!,3<%!t[%!#@3-N!#@3:O!#@3A3!#@39F!8|P,SF5!#>V4Q!up%6!tZ$!#?z;O!#?z1O!#?z?Q!#?z'?!&VG+Ez!t16!#@r,!#?W:5!#?W4!#@x'!#Mi$F5!#?<@R!#?<'6!#?<1zQC^O2QDD!#>O95O1!#5Y$66!#>O'RQ21QE~QEz!#>O$6!#>O>A!#>O,S!#>O'7!#>O4=!u@&QE^pB013]!s+$!s2$2e!s+$f!s+$g!s+$i!s+$!<%7$o!s+$p!s+$r!s\$_!s+$`!s+$!%3T$!8=7$!#=s%!s>$!#i8$!#m?$!$q?$!t4$3!#s~$!%&+$!|\$!#<y'!#=J'X!#{D'O!#V}6!sG&!#|,$F7!#=R9i!st&F7O!#W3%h!#=Z-hQ>!#3$%i!#=Z26p!$sv%p!#TK$!tc-3f!vv%!#=k$!#4}%iQ>o!#=k%!s8&cp!&Qg%!#=k,7!s|&u!sq&4f!+5>&!#=o6!'p3+!#6A$!t6%!s`%5f!9mr$58!#=sK=!#=s49!#=s]m!v306f5!z`$!#Wi=!sP&7f!{2$SF8!#>@'kQF8!uX$!#>@26!#>@2l!#>@$F!%'5$!8tl$3!#6E$!#>65n!#>61J!#8,$!#>679!#>6%8!#>6%!%Ds$F!9QX/!+x=6!#>J~!#>JT!#>6%=!#>649QF!sA$!u97!u&,!tZU:!#>6-!+fh$!8:}$61p+060!#>6'!8:z$5:QCW!#>6,K!#>6'o!#>6&=!#>6=L!#>6C!#UF$!tP%!#Q^%3SF:!#;V$!#>6,!8;`%5m!#>6'M!#>6T!zB$;f:O3SF;!#Wr+QF;!#Ws76!%$>$!s]%<f;O3Q?B!#W};!sN&=f<!8Ad&!#X/4!sJ&>f=O!,xg$63!{X0Op+03N!#>v+!#l#$?!;|C%!,Cs&!sl&?f!6vX%!#?7-F6!#?7+Q!#XK-!s[&@f!:eC$!#?H0R!#?H:S!#?HA7!#XUD!tG&CfB!8?j$!#X_<U!w5%!t|-DfC!t|%!#?j;S!#?j1S!#?j?U!#Xf45O!#Xf5V!#A6$<!t[0EfD!#5`$=!#@?:T!#@?<9!#@?=7!tQ+!v\<GfF!v\1SF>!#@n@V!#@n':!#@n0F<Q8bQ!$yJ%O2QDd!#@v99O1QF=!sh%!#@v&!sk$F=QF!$%h$6:!#@v>E!#@v,W!#@v';!#@v4!&-m$F>Q38!uz>HfG!uz%!#?9&0!#<%&g049kSF?Q2Wn10113C0002!s%$!s#$i3i1!#@X$ig04:HSF!0$d'f0O6QF?g04:dQ!#@>3IfHO!#W7+3f!$,o%!$,]%!#Bm~!#BmK!s+$Y!sb$I!$_J%!uy&10!#>S%I13Cp!#9--!/Ry,?p!,qY&]p+!46y-np!1rV/:p!6&G41p!5M?4Sf0O!#us$!v<%Vi3j3Hb!u/%j!&#i&!s$5QBJe!sD=!s$7Q?:!%_>$7!y^'!5NU$G!#9c$;!&8v'O2SFA!53=$p!$`]%4jQ?;O4SF!-@w$2<Q:FQFAQFBp!8ZV&3!t4%i3k2P!4Sg$ki3l2P!%=t$l!$cU'!$17$101!$1E$0!$d%'m2P!$1n$m!sREn2P!$0E$n!sREo2P!$e%$o!sR?213>i3p3DS!sS%pi3q3D!s`&q!s`'1!t4<r3D!0i$%r!sS+1!t5;s3HBD!sS$si3t3HCF!s3$t!uCEu3HC!{S%u!sSC!s+$_!syEv3HTP!sy$v!sS+1!sy=3<!sL?!$A~$w4Hfr'!sT$wi3x5Henv!s5%x!wJEy4KEEP!s4$yp+01Z!$kq$!uI+z!tN7!$jd-!s+${!sLCi3z2u!4[^$!sxDi3{2u!{;%!s~F|2u!{[%|!sRE}2u!{[%}!sRE~2b!4]l$~!sRD402b!uR$40!sRE12b!uR$41!sRE22b!uR$42!sRE32b!uR$43!sRE42b!~/$44!sRE52b!|x$45!sRE62u!s~%6!sRE72u!s~%7!sRE82u!s2$48!sR=i492DO!sL$9i4:2DR!s2$:!sX+!}I;4;2EV!sR$;!sRE<4PRES!sT$!}P@!sT%=3ST!}@$4=i4>2WM!s2$>!t5E?3MI!s_%?!sSE@4AR!t5&@!sTC!u&EA2H!vX%A!sRC!s+$?!x+C!s+$J!sLHyO8O6Q:FQ;8Q;If9!s1$=Q;HQ2JQ13!#vM93!$~l3SFCQ1!#V3'1Q!72U$:|Q1Vf0!sf'!#Dx'3@O1!72[-SFDO2O2SF!;H`%;0Q1Vp,3phiQ;1O1!sg1!s9%!72N,SF!3PE&2x!#Od%I!u6=Q;<O1SFG!u71!u4;!ux;@!ux3Q!u:%O2SFH!u:+f0Q!tj:3sf[Q3s!tB&!sY-Q8i!ue+f0!75,0!sn03P!%#T$!vF%!w\&!u=&FEQ:!'&&&Ip+02;QFCp,3PHI!sO$p+!?&0$FIO6!tQ&;:!tW$C!ws5?O1!7#<0O2Q;9O2!$F1/;3O1SFJQ!$Eu+FK!$Eu-FJ!$Eu,FL!$Eu@FKQ!$EE0FJO1SFM!$EugFJQFM!$C=%F!#hG+!s=$!$EuC2;O4QFL!$Eu<!:>5$SFN!$Eu3FO!$Eu1FNO1SF!%Pe%FQQ!$Eu+F!%?89FOQF!%?#KFNQF!%>n&F!%PeN2>O4QFR!$Eu26CQ!6xg%!tq$SO!$D5,F!$%p$!:j8Q2R!vJ%T!sq0!%6O$!%85';bO2SFU!sI0U!sI%>Q;e!%7t-;e!%7t93:O2SFV!%7wDff!~3+SFW!%5[-FW!%5[<fh!s\-X!%5T6!$G$/!%7#7!#rK'!sl%Y!tJ0Y!%7#D3!::i-SFZ!#7<%[!tW1g04;CSF\!sh8N!sh0]!tP%!#Wa'8hQ1CO!~D$!,e=%QFZ!sn'hQF[O2Q24Q!tH+_!#ZD+g04;dSF`!sC%Q4cQ5Lg04<KO2SFa!#XK%8hO2eSFb!#Nk$!uo&_!#ZV$F_!#WB&F@g04=1SFc!u98P!u90d!tY&eeQFeQ!ul1fm!#7e2^!#^r+!sK+n!st-f!uc,8bQFf!$2A'4!s3'SFg!uk,QF`!s>%Q!uJ2!<Bv%Fg!uJ,Q!uE1fo!tE-h!t%&ieQFiQF\Q<!%@#$!w`,25!w`+!6OF$3Q<!u='25Q8bQ<3!{a&Q24!s3'SFk!t{1!s>$Q!wV+25!wV$l!u20k!u2&k!sv'!u2%<:!sy&meQFmQF\fr!%@+$!#^7+3!tr$SFnO1SF!435$3fs!tt&43Q8bfs!%@=%Q24!s2&SFp!tr0!s=$QFaQC>eSFq!ti0p!ti&!6#j%!ti&!5oJ%SFreQFrf0Q2WQ5Gf?f0f!+7K&>SFsQ5GQ5JpB1!s5$tf@!&AG$Fu!:nF0!s%/!&AP/g04>KSFv!|7$!&Aa3!s%2CHO1SFwO1SFxO1SFyO1SFzO1SF{O1SF|!xk%R!sf$S!so&F{O2SF}O3O3SF~Q!:n{$!t7$!tC%F~Q8W!s:2!tW/F|O2QF}O3SG0!sd5G0!sd4g04?4!u_$L!:iZ<!s%~!s%E8!/IV$!s$~!s$&2SG1!vq'V!w$1V!v}'zO2SG2O3QG2!%z~%!vx&!s`/W!%y7,!&GJ4Q!&4}7!&4w%2!&5;=7!&GL%7O2O4f7!&50,7!&5J/!&6#7!sp86!sp?f7!&6i9!sb%5!sb'!sD$CK!tS1O!&HnFX!&6zdN!&0H,!:qv$G3O1SG!-ji%SG5!&68'!s}?G5Q5]Q!=3X%cQ1cO3SG6!&H6&7SG!&7wD!s=8g04?]!u\UG6Q8\Q5\!tO'6SG8!:x[I!&L?'NQG!$?3$2Q8\!&9I$g04@ASG9!t1&!&Lk-!vO'O3QG5O3SG:!:y5,!upB!x5\!&:u,!&NiJCbO2SG;!w`+!&<V_!sy&cO2SG<!xo$d!&=UfG<Q8\Q!ts+!sra;!tfm!=;q%L!;#^%Q!=:i-!ytI!yQ%!&QB%g04@dSG=!x5,O8!s$/!&@'LpB013Di4B4__x!#`P$Bi4C4__x!#a2$Ci4D4__x7!s4$!&Qs1!s%+!#>a%f6O2Q1Hf6!#>_'nQF!&[a&G!/vv$3f6!#?y'f7O2f8!#?f,!so+3O2Q1Bf3f!6BZ%Hf6!$4P%!si$7f6O3Q1Hf7!s<&B!v{'f6O2g04AKSG?Q2?f7f8!t2%!#w`4!s+>!&Sf7pB114B!s+$C!s+$Df0Q24fy!#Bg$8b!s0&fy!;K%73\O4O2Q;|Q<Lp,1Cf5f6ftp!+-j&kp+03Tp,2C1O>!wu$!;''$!;&q$Ui4E2zhpB214EQ!uQ$p,1CQ<CO2!s'$ei4F3H10!sH$Fi4G2H9!s2$Gi4H2H8!s2$Hi4I2H7!s2$Ii4J2H6!s2$Ji4K2H5!s2$Ki4L2H4!s2$Li4M2H3!s2$Mi4N2H2!s2$!%Zd$=i4O2H!t@%Op!#wI%!$k@B!;4kU!ud,:}O2!s'%!$wq>!#Uv$O1SG@!#Xz,GA!#Xz-G@!#Xz,GB!#Xz@GAQ!#XJ0G@O1SGC!#XzgG@QG!=Us&G!;J@+!s=$!#XzD<O4QGB!#Xz2;NO2SGD!#Xn3GE!#Xn1GDO1SGF!#Xn$GG!#Xn,GH!#Xn8GEQGG!#XnJGDQG!=X+&GF!#XnN?O4QGH!#Xn8`!#?G&I!#WX-G!0fH$!#XnG;cO2SGJ!se0!&j2$!#Xb+fO2SGK!sI0!<$s$5>Q;m!#Xb/m!#Xb1;n!#XUEg!#Q7+GL!#W1-GL!#XU=iO!#SY/!#XR@!#V_&!#N}%]!s~2!#Tk%!sj1f2!#NV$GM!;D3;Q!;Cb-!#;<?_Q8\Q!;:x+!s/'5_O3!;;''!#:JF!tV'E!|M$Q21!;:_$1f!'5I$3!#7X-f0Q;]!$2t$fm!y@%!sw$!#6L-!#4Pr!}i%:yQ21Q:[!s+&:y!tk%!#4Z5;M!#4N$N!#4N-O!#4N/N!#4N-P!#4NAO!#4N2NO1SGQ!#4NhNQGQ!}z'Q!#4N+NQGQ!#4ND=O4QGP!#4N3QO2SGR!#4N4S!#4N2RO1SGT!#4N%U!#4N-V!#4N9SQGU!#4NKRQGT!uR'T!#4NN@O4QGV!#4N8!:_N%SGW!#3D/W!#4NMgO2SGX!se0X!#4N0!#;5,UO2O2SGY!sU0Y!#4Z&!#ej%!~c'V!#4Z2p!#4Z9!#e<%!s^'X!#4C=j!#4COZ!s~0Z!#eNE!$AJ&!#6'$!#d+%G!#eN1QF\!#5$&!#bG+G!#dm,G!#dm%!sg+\!#`'0!s>$!#b$1G\O2Q1HQG\!#b$;!tt+R!tt-!t0&]eQG]!tg$h!tg2!v]/p!uS-^Q!#d0-G^!tE'24!s3'SG_!u-2^!u-6!#fT%G_!u-<fq!t|3`eQG`QF\!#bJ&Q!#cr+;Q!#cr/;!#cr-!s3%SGa!#cr1;Q25Q!#cc0Ga!te&a!#cc1<!sj&beQGbQF\!#b2%Q!#cM'uQ!#cM-u!#cM,!s2%SGc!#cM0uQ43Q!#cF0G!:B2%Gc!#cF0v!sh&deQGd!#cF$FsQFtQ!#bz>!s%5!&}^0!#aV-G!#bJ4xO2SGeO3O3SGf!s;'wO2SGg!#ao2fQCI!s:5!#b?4f!#b}AyO2QGeO3SGhQ!t45h!t46h!t4%!s4,!#_D1!#_FI!s+$!#]P$8O2!'#I/!#_Z>=!sZ&=O2O4f=!s\-6!sP::O2!#^=$!#_nE!sZ'<!t+$9!t+-5!s2-3!u@<;O2!tb0=!#aJ:!#_sD!#]xZQ!#]0Q9Q1!&GP%\Q!#\SN!#W=D8J!t2&G!|W$iO3QG=QGi!#Y1f!#Dd$5_!#_F/1!'d[&Gj!'&x$!#\>%LO2SGk!#[DgjQ5g!&rm%!#F7%!s>%i!tW';O2SGlO!v}+OO2SGmO!#ZI'[!s[$cO2SGn!u<'!sP%eO2SGo!s4'<O2SGp!|`&!#[YN8!v>18!wW18[O!u&+l!s=&GnQGo!}r,!sW2!u\%[QGi!sE/m!sb-!tt'!w9$!w-+!#\f\pB014B!s+$C!s+$Di4P4__x8!s4$Pi4Q4__x9!s4$Qi4R5__x10!s5$Ri4S!s5$!$;v$Si4T!s5$!$<Y$Ti4U!s5$!$><$UQ1!#7lI!#\o&!<f|$f<!#8y&!#]T'!#;Q&43f=O2f>!#9m,!#\`$!#]l$!AC_$Q21f!sN%;!s6$f>!sd$1Q1Vf9!sN$:O!;:K,8f;O!$TH,!sQ$f5!t?%f6!sz%Vf8!sW%!91W,!sG&Q21f7f:!s9&f;!sN&!1ME'f=!#^EE!#^9I!s+$P!s+$Q!s+$R!s+$!sb$4T!s+$Uf0Q<NQ8b!6H1%Q3zp+01If|Q3!?FF$p!5A#$O3f{Q4IQ8jf|Q21Q<!/$\%f|!#mm$qO2!sP%!$8{2f|!#@R0QGq!$5l-`O1Q<5!sa9!sK/!sk2<5!86L$!878+kO2f5f6fOfQfkOB!{;$!#`+/p!#_~$!wz'!sb/gO!87I-;{!s5%!t[:\!t[4!sI&j!sI/Q;{p+03]!$Zf-V!88S,;{!v^&x!#5|&r!tD7fx!t::fxQGr!t03!88o&bO2O2ei4V3H11!un$V!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$Mp!#az,p!#at+!#TDqp!#bv13bQFG!%nL-!8;Q%GsO6!$@W&<O1!$<q$Q;<!$>A,!&1j,pB013PfVQFGQGsO6O2!sd'p!$<v%FIO6Q;=eQ:FQ;>Q;Gf5!s1$?Q;Ff1!s1$DQ;!'$;$@Q;AQ1@Q28QBVQ;!&ki%3CQ!'Vy$;BQ;C!#3O%CQ;BO1SGtQ1VQGt!>'d$Gu!'VY:;BQGt!#R9&tO2SGvQ;CQGu!#RzJ!sg%Gv!>9t&tOB!'VR$!{K%GtQ!#Wb,w!#Wb'Gu!#WZ%x!#WZAwQ!#WZ1tO1SGy!#WZhtQG!>9,&GyO!#WZ'tQGy!#WZD:O4QGx!#WZ2:zO2SGz!#WZ4{!#WZ2zO1SG|!#WZ%}Q!#WZ,~!#WZ9{QG}!#WZKzQG!<+>&G|!#WZN=O4QG~!#WZ2;WO2SH0!#V;-H0O!#WQL[O2SH1!se0!#4r$!#WQ6!$?4$H!'Sm/H!'Sm%>Q;a!#e,/a!#WQ2m!#e,E!:fI+SH3!#Vh-H3!#Vh1!#eL%!$>ETL!#W5-H4!t304!#e:2]!t37!#e3+!%_3=!#e0A!#Et'5_Q5\!#d}I!tB$Bf!$Lf%1C!th&!>39$2!#pY5!3l`$1O!>24$!#dr}O4Q;@f=O6!#5n/!8ZP,f0p+!8ZO+!#5}$g04Ag!sH'Ap+03D!sn+!$hC,;!$hu$!sZ$^i4W2Z!$X$$W!$VDDX2ZP!sR$X!sREY2ZF!sR$Y!sREZ2ZL!sR$Z!$VN<O4i4[2Z!$YN$[i4\3HP!$Ww$\!s['1!$eN>E!$V]GxO:!;B@J9!<X'%2Q!:\q%O:!$pQ$!$pW4h!s+$!$p]$j!s+$!$pc$l!s+$!A2M$n!s+$!$pu-q!s+$r!s+$!$pi'0!/Ug&d!vu-12:!uF&3P12If0fkfYfUf=f<fIfEfDfCfBf;f@f:f>f2O@!y|$!$q_$:!;E$U!<BA1O!%Fd2!;]=$p+02MQ8uO3!$na$PO2Q!/WYL2Qf1O2Q9JO4Q!;E:&!uc&!x,$!;E40\!/aV+!:rJ~Dp!:LW4=p!:+a&!x}%p!;0cMbp!+Mv&cp+01`!/d&$2N!t=&Z!/tT~!/tT22\!#Gd&AQ!0S~02!+^e+EQ!/d>N2^O!0@wE2!+0E+2c!/d;22^!0S~5!AKt&21Q9!0k5U2!+0B+2[!/d's!u:$!+0:22`!+IT22!+07%H!8c1<H!8c112^!%,R4f3Q9HO3SH!4IOB9BO2QH!4IO3!t24!+<V,!sR/!#Lh&!vr&!+:m3!}Q&!/cgof4!:r><!8V#$!+IB$cQ!<q_N^!%+{$AQ!#QV51^!#PL/!zC+QO2SH7O!:<c&SQH!y^$T!#Ox$!}H+!wV%!}H0Q!:r5D8qf0O2SH!%?E$f1QH!y]$ZO!;z7~!u~/!8s\4!sC,!;z7<^O2SH9O!9,D4H9!:r'%X!s'$O!yB0!wf$!:r$8H:p+01XO:e!<41POp!#9_%p+02P!<41&\Q!sv,pB212!s++!#=9&!${~+!$~V:!sX$!?Zm$g!s+$i!s+$o!s+$!>Qt$f!sD-h!sJ-!#EK$!#=}/!$p:Gn!tb?!sL+o!sLHp!sLHq!tf?!u|+ri4]2B!up$4]!s>$!%}=$`!s+$ai4^3HB!#Cw$^i4_2DI!s2$_i4`3_H!#c'$`!#D8B!w\2!$tNA!sF5i4a3HZ'!ts$a!u,$si4b3HA!wr$4bi4c3HKX!t[$!%3[%!#EsDd2E!#e'$!sRFe2E!ua%e!sREf2HU!sR$f!y/G3e!sLCi4g2HZ!sx$g!sxH!tF>i4h2HA!vS$hQ2TQ!Ai&BQ2PO7p,4GRET!s5&2O6g04CI!sbAfvftQ2OfwO9p,5GDEFL!s9,4!#LH$4hi4i3HL!#Km$i!u2$bi4j4HFR!${t$ji4k5HCEI!#Jd$ki4l4CAL!s4%li4m4ART!w_%mi4n3MST!s3$ni4o3F!$~P%oi4p3HF!sM%pi4q3Ha!}p$4qi4r3Hlo!s3$!%:[$ci4s3PRE!s9$si4t2H!s2%ti4u2cf!s2$ui4v3PM!z$$4vi4w2Σ!s2$wi4x2!sv&xi4y1s!s1$yi4z1!sT%!AT#$Hi4{2f!s8%{i4|1!|o%|!sC$!s+%}!s+$~!tc$0i4}3s!#lq%}i4~3s!#m5%~i502s9pB0150i512s8!s2$1i522s7!s2$2i532s!w8$53i542s5!s2$4i552s4!s2$5i562s3!s2$6i572s2!s2$!6er%!s+$!#`C$!%/j$!#Pt$!%0v$!#Q\$!sP%Bi582s!sV$58i592s!tv$5!tp$3!tj$3!s2%:i5:2tp!sD$:i5;2g!s2%;i5<2s!s2%<i5=2ra!s2$=i5>3DJN!s3$>i5?4HOM!wa$5?i5@3OW!sA%@i5A2DJ!s2$A!t8$!%?4%i5B2H!|/$5B!s8$Zi5C3Hf!xy$5Ci5D2Kx!s2$!%8>$@!s+$Ai5E1!s\%!t;$!%?v$3!y}$3Pi5F5flush!sG$Fi5G2n!xl$5Gi5H2n!{:$5Hi5I1S!s1$Ii5J1!zU$5Jg04D_eo").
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
