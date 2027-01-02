(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/ZApiOk.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 399 lines of code are new or changed and 7 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Prelim ZApi ZHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflateRel RefDeflSafeI1 RefDeflSafeI5b DeflateTaintTop.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import InflateState Inftrees InflateFast InflateArms Inflate HarnessSmall ZApiInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefZApi RefInflateRel RefInflateInit1 RefInflateInit_run RefInflateSafeD RefInflateSafeS2 RefInflateSafeS3 RefInflateEqS RefInflateEqB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import InflateFrameIn InflateCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import BoundArith BoundDefs BoundFw BoundTfb BoundMc BoundSlow BoundCore BoundCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZApiOk () := KReplay.lz_vm "##x3I47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf<4list00!sF,7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit1Z8ZApiInst7istream00C!sxa7RefZApi8bytes_ok!uV25Logic2eq!t8d6ZIface7zlengthC56Stdlib6ZArith6BinInt1Z2lt!sB<3powK!w#?2!sD=8positive!sKI3!v#83and00!u2>e!tm@1!vbdApiOk4IINV!wUi;zs_total_inC!z[j4iz_z!tmi<!tm+ou!y,>add!sC=max!sC=sub!sC<6of_nat!}j`4Spec8ZHarness4ires!|Xd!w/+5zinstC!tnm:iloop_pure!s|e4ZApi5i_end!ssj4Z_OK!}N84True!#6{-!sB-5False00K!#8H?1C4!xu&9micromega;ZifyClasses7rew_iff!sMB5mkrelC!tV78iff_reflK!#6a:1!t'Eapp!zn<8max_spec!#7j8or!#4h=>pow_pos_nonneg!sN<:pow!sJ&K!#;P@2I!uC5:ZM!uN,!t#$!x{$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#7{?3!t6K2!z@A2!u{N1!wCB1!sr66VarMap1t!u$8!sD,!x#7!sD,!wq75Tauto8GFormula08I!v0C7!sQ'0C!su;5eK!#BM?uni!t\?4kind!u~8!t|36!sJF5!sJF4K!ulL1!z0>5PExpr!sI8!st13Op2!tg8!sp24!sIE!#AHG!z2>!wR$!u$J!wYG3!t9<6option!|;8!uK23!yq<8B!t7&!sH6!}$-CZ!sT$Checker_sou!zN?bool!#9[=!sF%1!t@A=!t@0!sR6!}>&4find!#Kq;4and!#@d<3ltb!u<=prod!#@/a!#?906i_call!sxn8i_out_ok!uY=eqb!#?Yi<Z_STREAM_ENDK!#D8r1!w/ozsto!#C>f!sx+9i_next_ok!uot3!sxt2!{u<9andb_pro!#Ap<6ltb_lt!#C=8eq_ind_r!yhj2IS!ty<3fs!#K5`1Z<InflateState=i!s3%_state!#V}c!#NS%4ZRet!#L4c<!x,&Small9!tw'p!#Q;kwans!#R0n!ssl8zi_z!#5jc!wT+:Z_NO_FLUSHK!#7}@1K!u8j!#\l'1!u9i7zr_strm!{~=s!#PRa!t9+9zr_output!svi5zr_rc!srdApiOk:icall_ste!#4X34Znat5Nat2Z8inj_succ!sJ>9i!#O/&!#I`?!#E]E7!#Li=N!#NJE3Op203!v>b?Ref!#5,&afeD3!#^=k!#=u/!syi4Z_OK!sqi;zr_consumed!#::76eq_sym!#Cr=e!#]u=leb_le!t#<in!#_;<8eqb!#Vi6!}i,7reflec!#8vd!|'&;iend_rc_INV!u%83no!#=W83iff!s?,7!#YB%9Morphisms5flip!#>},7Program6Basics4impl!sf?Iiff_flip_impl_subrelation!#I7'4Bool!s'$=andb_true_!teBB!so-_proper!sU?:respectfu!t{6>!sM+_Prop@and_iff_m!s=&!us=flip!tE?F!tt/!tQ?!sY,@!sY1f!sS@F!y]$xive!uz&_proxy!wV@!sY,!sc0!s\7?R!wq'!s6%=iff_R!s\'!#`773and!#I/f4ZApi:i!#kDh!sx,;i!#jO+!u68!#dY$!u7f6Prelim!#r/'!~Eh9!#P=$_eq!#SPA2!~J85proj1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma dinit0_some : exists zr, dinit0 = Some (Some ds0, zr).
Proof.
  unfold ds0. destruct dinit0 as [[[s|] zr]|] eqn:E.
  - exists zr. reflexivity.
  - exfalso. assert (H : match dinit0 with Some (Some _, _) => true | _ => false end = true) by (vm_compute; reflexivity).
    rewrite E in H. discriminate H.
  - exfalso. assert (H : match dinit0 with Some (Some _, _) => true | _ => false end = true) by (vm_compute; reflexivity).
    rewrite E in H. discriminate H.
Qed.

Lemma ds0_fields :
  (ds_level ds0, ds_strategy ds0, ds_status ds0, ds_wrap ds0, ds_strstart ds0, ds_lit_bufsize ds0, ds_w_size ds0)
  = (6, 0, INIT_STATE, 1, 0, 16384, 32768)
  /\ (ds_sym_next ds0, ds_pending ds0, ds_bi_valid ds0, ds_lookahead ds0, ds_block_start ds0, ds_match_available ds0, ds_match_length ds0)
     = (0, 0, 0, 0, 0, 0, 2)
  /\ dz0 = ZIface.mkZS 0 0 1 2 MSG_NULL
  /\ (ds_gzhead ds0, ds_insert ds0) = (0, 0).
Proof. split; [vm_compute; reflexivity | split; [vm_compute; reflexivity | split; vm_compute; reflexivity]]. Qed.

Lemma tuple7_eq : forall a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 : Z,
  (a1, a2, a3, a4, a5, a6, a7) = (b1, b2, b3, b4, b5, b6, b7) ->
  a1 = b1 /\ a2 = b2 /\ a3 = b3 /\ a4 = b4 /\ a5 = b5 /\ a6 = b6 /\ a7 = b7.
Proof. intros. injection H as E1 E2 E3 E4 E5 E6 E7. repeat split; assumption. Qed.

Lemma tuple2_eq : forall a1 a2 b1 b2 : Z, (a1, a2) = (b1, b2) -> a1 = b1 /\ a2 = b2.
Proof. intros. injection H as E1 E2. split; assumption. Qed.

Lemma HI_fresh : forall s z, DD s ->
  ds_level s = 6 -> ds_strategy s = 0 -> ds_status s = INIT_STATE -> ds_wrap s = 1 -> ds_strstart s = 0 ->
  ds_lit_bufsize s = 16384 -> ds_w_size s = 32768 ->
  ds_sym_next s = 0 -> ds_pending s = 0 -> ds_bi_valid s = 0 -> ds_lookahead s = 0 -> ds_block_start s = 0 ->
  ds_match_available s = 0 -> ds_match_length s = 2 -> ds_gzhead s = 0 -> ds_insert s = 0 ->
  zs_total_in z = 0 -> zs_total_out z = 0 -> HI s z.
Proof.
  intros s z HDD L S St W Str Lb Ws Sn Pd Bv Lk Bs Ma Ml Gz Ins Ti To.
  constructor; try assumption.
  - left. repeat split; assumption.
  - intros _. destruct (cov_nil s Sn) as [C N]. constructor.
    + rewrite C, Str, Bs, Ma. reflexivity.
    + intros j Hj. rewrite N in Hj. lia.
    + rewrite Bs. lia.
    + rewrite Ml. intros H; discriminate H.
    + rewrite Ml. lia.
  - rewrite Ti. unfold AposI. rewrite Lk, Str, Bs. lia.
  - rewrite Ti, To. unfold AposI, Mloc, paid. rewrite Lk, Str, Bs, Pd, Bv, St, W. vm_compute. discriminate.
  - left. exact Ins.
Qed.

Lemma dpure_eq : @HarnessSmall.dpure = @DeflateSafe.dpure. Proof. reflexivity. Qed.
Lemma dhooks_eq : HarnessSmall.dhooks = DeflateSafe.dhooks. Proof. reflexivity. Qed.
Lemma dinit0_unfold :
  HarnessSmall.dpure (deflateInit2_m HarnessSmall.dhooks (zc_none zstrm0) Z_DEFAULT_COMPRESSION Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY)
                     (dchs (fun _ => g0)) = dinit0.
Proof. unfold dinit0, dinit_run. reflexivity. Qed.
Lemma dinit0_safe : exists zr,
  DeflateSafe.dpure (deflateInit2_m DeflateSafe.dhooks (zc_none zstrm0) Z_DEFAULT_COMPRESSION Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY)
                    (dchs (fun _ => g0)) = Some (Some ds0, zr).
Proof.
  destruct dinit0_some as [zr E]. exists zr. rewrite <- dinit0_unfold in E. rewrite dpure_eq in E. rewrite dhooks_eq in E. exact E.
Qed.

Lemma HI_init : HI ds0 dz0 /\ zs_total_in dz0 = 0 /\ zs_total_out dz0 = 0 /\ zstrm_okP dz0.
Proof.
  destruct ds0_fields as (E1 & E2 & E3 & E4).
  destruct (tuple7_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ E1) as (L & S & St & W & Str & Lb & Ws).
  destruct (tuple7_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ E2) as (Sn & Pd & Bv & Lk & Bs & Ma & Ml).
  destruct (tuple2_eq _ _ _ _ E4) as (Gz & Ins).
  destruct dinit0_safe as [zr E].
  pose proof (dinit_DD (zc_none zstrm0) Z_DEFAULT_COMPRESSION Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY ltac:(unfold DEF_MEM_LEVEL; lia)
                (dchs (fun _ => g0)) ds0 zr E) as HDD.
  clear E1 E2 E4 E. revert L S St W Str Lb Ws Sn Pd Bv Lk Bs Ma Ml Gz Ins HDD. generalize ds0.
  intros s L S St W Str Lb Ws Sn Pd Bv Lk Bs Ma Ml Gz Ins HDD.
  rewrite E3. cbn [zs_total_in zs_total_out].
  split; [apply HI_fresh; try assumption; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  unfold zstrm_okP. cbn [zs_total_in zs_total_out zs_adler zs_data_type]. lia.
Qed.

Definition DINV (d : list Z) (x : dstream) (ai : Z) : Prop :=
  HI (dz_s x) (dz_z x) /\ zstrm_okP (dz_z x) /\ 0 <= ai <= 1 /\ zs_total_in (dz_z x) + ai <= zlength d
  /\ (ds_status (dz_s x) = FINISH_STATE -> ai = 0).

Lemma zlen_first_skip : forall (d : list Z) t a, 0 <= t -> 0 <= a -> t + a <= zlength d -> zlength (zfirstn a (zskipn t d)) = a.
Proof.
  intros d t a Ht Ha H. unfold zlength, zfirstn, zskipn in *. rewrite length_firstn, length_skipn. lia.
Qed.

Lemma cbound_eq : forall n, 0 <= n <= 2 ^ 20 -> compressBound_m n = cbound n.
Proof.
  intros n H. unfold compressBound_m. apply wrap64_id. pose proof (cbound_range n H). unfold cbound in *. lia.
Qed.

Lemma dcall_step : forall d x ai ain flush,
  bytes_okP d -> zlength d <= 2 ^ 20 -> DINV d x ai ->
  ((flush = Z_NO_FLUSH /\ ain = 1 /\ zs_total_in (dz_z x) < zlength d /\ ds_status (dz_s x) <> FINISH_STATE)
   \/ (flush = Z_FINISH /\ ain = ai)) ->
  let zc := zd_zcall d x ain 1 in
  let r := deflate_m (dz_s x) zc flush in
  let x' := mkDZ (fst r) (zr_strm (snd r)) in
  let ai' := zlength (zc_input zc) - zr_consumed (snd r) in
  DINV d x' ai'
  /\ (zr_rc (snd r) = Z_OK \/ (flush = Z_FINISH /\ zr_rc (snd r) = Z_STREAM_END /\ ds_status (fst r) = FINISH_STATE))
  /\ (flush = Z_NO_FLUSH -> ds_status (fst r) <> FINISH_STATE)
  /\ zs_total_in (dz_z x') = zs_total_in (dz_z x) + zr_consumed (snd r)
  /\ zs_total_out (dz_z x') = zs_total_out (dz_z x) + zlength (zr_output (snd r))
  /\ 0 <= zr_consumed (snd r) /\ 0 <= zlength (zr_output (snd r)) <= 1
  /\ (zr_rc (snd r) = Z_OK -> 0 < zr_consumed (snd r) + zlength (zr_output (snd r)))
  /\ zs_total_out (dz_z x') <= compressBound_m (zlength d).
Proof.
  intros d x ai ain flush Hb Hn (HI0 & Zok & Hai & Hti & Hfin) MODE. cbv zeta.
  pose proof Zok as (T1 & T2 & _).
  assert (Hain : 0 <= ain <= 1 /\ zs_total_in (dz_z x) + ain <= zlength d /\ (ds_status (dz_s x) = FINISH_STATE -> ain = 0)).
  { destruct MODE as [(_ & -> & Hlt & Hnf)|(_ & ->)]; [split; [lia|]; split; [lia | intros E; contradiction] | split; [exact Hai|]; split; assumption]. }
  destruct Hain as (Ha1 & Ha2 & Ha3).
  assert (EL : zlength (zc_input (zd_zcall d x ain 1)) = ain) by (unfold zd_zcall; cbn [zc_input]; apply zlen_first_skip; lia).
  assert (Hzc : dcall_wf (zd_zcall d x ain 1)).
  { unfold dcall_wf. rewrite EL. unfold zd_zcall. cbn [zc_strm zc_avail_out zc_input].
    split; [exact Zok|]. split; [lia|]. split; [lia|]. apply bytes_okP_zfirstn, bytes_okP_zskipn'. exact Hb. }
  assert (HFL : flush = Z_NO_FLUSH \/ flush = Z_FINISH) by (destruct MODE as [(F & _)|(F & _)]; [left | right]; exact F).
  pose proof (bcall (dz_s x) (zd_zcall d x ain 1) flush HI0 Hzc HFL) as BC. rewrite EL in BC.
  assert (Estrm : zc_strm (zd_zcall d x ain 1) = dz_z x) by reflexivity.
  assert (Eao : zc_avail_out (zd_zcall d x ain 1) = 1) by reflexivity.
  rewrite Estrm, Eao in BC.
  assert (Hn0 : 0 <= zlength d) by (unfold zlength; lia).
  assert (HB0 : zs_total_out (dz_z x) <= 2 * 2 ^ 20 + 13).
  { pose proof (HI_total_out _ _ HI0) as B.
    pose proof (phi0_budget (zs_total_in (dz_z x)) (zlength d) ltac:(lia)) as PB. pose proof (cb_budget_le (zlength d) ltac:(lia)) as CB.
    pose proof (cbound_range (zlength d) ltac:(lia)). lia. }
  specialize (BC ltac:(intros F; destruct MODE as [(_ & -> & _ & Hnf)|(F4 & _)]; [split; [lia | exact Hnf] | rewrite F in F4; discriminate F4])
                 ltac:(intros E; exact (Ha3 E)) ltac:(lia) ltac:(lia) ltac:(lia)).
  cbv zeta in BC. rewrite EL.
  set (r := deflate_m (dz_s x) (zd_zcall d x ain 1) flush) in *. clearbody r.
  destruct BC as (HI1 & RC & NF & FIN & ETI & ETO & CON & OUT & Zok1 & _ & PRG).
  unfold DINV. cbn [dz_s dz_z].
  assert (HB : zs_total_out (zr_strm (snd r)) <= compressBound_m (zlength d)).
  { pose proof (HI_total_out _ _ HI1) as B. rewrite ETI in B.
    pose proof (phi0_mono (zs_total_in (dz_z x) + zr_consumed (snd r)) (zlength d) ltac:(lia)) as PM.
    pose proof (phi0_budget (zlength d) (zlength d) ltac:(lia)) as PB. pose proof (cb_budget_le (zlength d) ltac:(lia)) as CB.
    rewrite (cbound_eq (zlength d) ltac:(lia)). lia. }
  split.
  { split; [exact HI1|]. split; [exact Zok1|]. split; [lia|]. split; [rewrite ETI; lia|]. intros E. rewrite (FIN E). lia. }
  split; [exact RC|]. split; [exact NF|]. split; [exact ETI|]. split; [exact ETO|]. split; [lia|]. split; [exact OUT|].
  split; [exact PRG | exact HB].
Qed.

Local Ltac pz := change (@Prelim.zlength) with (@zlength) in *.

Lemma d_call_eq : forall d (dsa : dstream * Z) flush,
  ZHarness.d_call zinst d dsa flush =
  (let zc := zd_zcall d (fst dsa) (if flush =? ZApi.Z_NO_FLUSH then 1 else snd dsa) 1 in
   let r := deflate_m (dz_s (fst dsa)) zc flush in
   ((mkDZ (fst r) (zr_strm (snd r)), zlength (zc_input zc) - zr_consumed (snd r)), zr_output (snd r), zr_rc (snd r))).
Proof.
  intros d dsa flush. unfold ZHarness.d_call. cbn [ZApi.d_deflate zinst]. unfold zd_deflate. cbv zeta.
  change (ZApi.DS zinst) with dstream.
  destruct (deflate_m (dz_s (fst dsa)) (zd_zcall d (fst dsa) (if flush =? ZApi.Z_NO_FLUSH then 1 else snd dsa) 1) flush) as [s' zr].
  reflexivity.
Qed.

Lemma DINV_meas : forall d x ai, zlength d <= 2 ^ 20 -> DINV d x ai ->
  0 <= zs_total_in (dz_z x) <= zlength d /\ 0 <= zs_total_out (dz_z x) <= compressBound_m (zlength d).
Proof.
  intros d x ai Hn (HI0 & (T1 & T2 & _) & Hai & Hti & _).
  assert (Hn0 : 0 <= zlength d) by (unfold zlength; lia).
  pose proof (HI_total_out _ _ HI0) as B.
  pose proof (phi0_budget (zs_total_in (dz_z x)) (zlength d) ltac:(lia)) as PB. pose proof (cb_budget_le (zlength d) ltac:(lia)) as CB.
  rewrite (cbound_eq (zlength d) ltac:(lia)). lia.
Qed.

Lemma d_step_ok_true : forall d cl x x' ai' bs,
  0 <= ai' <= 1 -> 0 <= zs_total_in (dz_z x') -> zs_total_in (dz_z x') + ai' <= zlength d ->
  zs_total_out (dz_z x') = zs_total_out (dz_z x) + zlength bs -> zs_total_out (dz_z x') <= cl ->
  ZHarness.d_step_ok zinst d cl x (x', ai') bs = true.
Proof.
  intros d cl x x' ai' bs H1 H2 H3 H4 H5. unfold ZHarness.d_step_ok. cbn [ZApi.d_total_in ZApi.d_total_out zinst fst snd].
  unfold Prelim.zlength, zlength in *. rewrite !andb_true_iff. repeat split; first [apply Z.leb_le; lia | apply Z.eqb_eq; lia].
Qed.

Lemma dloop1_ok : forall fuel d cl dsa out, bytes_okP d -> zlength d <= 2 ^ 20 -> cl = compressBound_m (zlength d) ->
  DINV d (fst dsa) (snd dsa) -> ds_status (dz_s (fst dsa)) <> FINISH_STATE ->
  (zlength d - zs_total_in (dz_z (fst dsa))) + (cl - zs_total_out (dz_z (fst dsa))) < Z.of_nat fuel ->
  exists dsa' out', ZHarness.dloop1 zinst fuel d cl dsa out = Some (dsa', out') /\ DINV d (fst dsa') (snd dsa').
Proof.
  induction fuel as [|f IH]; intros d cl dsa out Hb Hn Hcl HD Hnf Hm.
  - exfalso. destruct (DINV_meas d _ _ Hn HD) as [M1 M2]. rewrite <- Hcl in M2. cbn [Z.of_nat] in Hm. lia.
  - cbn [ZHarness.dloop1]. cbn [ZApi.d_total_in ZApi.d_total_out zinst]. pz. change (ZApi.DS zinst) with dstream in *.
    match goal with |- context [if ?c then _ else Some (dsa, out)] => destruct c eqn:Econd end.
    2:{ exists dsa, out. split; [reflexivity | exact HD]. }
    apply andb_prop in Econd as [Ec1 Ec2]. apply negb_true_iff, Z.eqb_neq in Ec1. apply Z.ltb_lt in Ec2.
    destruct (DINV_meas d _ _ Hn HD) as [M1 M2].
    rewrite d_call_eq. change (ZApi.Z_NO_FLUSH =? ZApi.Z_NO_FLUSH) with true. cbv iota zeta.
    pose proof (dcall_step d (fst dsa) (snd dsa) 1 Z_NO_FLUSH Hb Hn HD ltac:(left; split; [reflexivity|]; split; [reflexivity|]; split; [lia | exact Hnf])) as ST.
    cbv zeta in ST. change ZApi.Z_NO_FLUSH with Z_NO_FLUSH.
    set (zc := zd_zcall d (fst dsa) 1 1) in *. clearbody zc.
    set (r := deflate_m (dz_s (fst dsa)) zc Z_NO_FLUSH) in *. clearbody r.
    destruct ST as (HD' & RC & NF & ETI & ETO & CON & OUT & PRG & HB). cbn [dz_s dz_z] in ETI, ETO, HB, NF.
    assert (Erc : zr_rc (snd r) = Z_OK) by (destruct RC as [E|(F & _)]; [exact E | discriminate F]).
    pose proof HD' as (_ & _ & Hai' & Hti' & _). cbn [dz_s dz_z] in Hti'.
    rewrite (d_step_ok_true d cl (fst dsa) (mkDZ (fst r) (zr_strm (snd r))) _ (zr_output (snd r)) Hai' ltac:(cbn [dz_z]; rewrite ETI; lia) Hti' ETO ltac:(cbn [dz_z]; rewrite Hcl; exact HB)).
    rewrite Erc. change (Z_OK =? ZApi.Z_OK) with true. cbv iota.
    apply (IH d cl _ _ Hb Hn Hcl).
    + cbn [fst snd]. exact HD'.
    + cbn [fst dz_s]. exact (NF eq_refl).
    + cbn [fst dz_z]. rewrite ETI, ETO. specialize (PRG Erc). lia.
Qed.

Lemma dloop2_ok : forall fuel d cl dsa out, bytes_okP d -> zlength d <= 2 ^ 20 -> cl = compressBound_m (zlength d) ->
  DINV d (fst dsa) (snd dsa) ->
  (zlength d - zs_total_in (dz_z (fst dsa))) + (cl - zs_total_out (dz_z (fst dsa))) < Z.of_nat fuel ->
  exists dsa' out', ZHarness.dloop2 zinst fuel d cl dsa out = Some (dsa', out') /\ ds_status (dz_s (fst dsa')) = FINISH_STATE.
Proof.
  induction fuel as [|f IH]; intros d cl dsa out Hb Hn Hcl HD Hm.
  - exfalso. destruct (DINV_meas d _ _ Hn HD) as [M1 M2]. rewrite <- Hcl in M2. cbn [Z.of_nat] in Hm. lia.
  - cbn [ZHarness.dloop2]. cbn [ZApi.d_total_in ZApi.d_total_out zinst]. change (ZApi.DS zinst) with dstream in *.
    destruct (DINV_meas d _ _ Hn HD) as [M1 M2].
    rewrite d_call_eq. change (ZApi.Z_FINISH =? ZApi.Z_NO_FLUSH) with false. cbv iota zeta.
    pose proof (dcall_step d (fst dsa) (snd dsa) (snd dsa) Z_FINISH Hb Hn HD ltac:(right; split; reflexivity)) as ST.
    cbv zeta in ST. change ZApi.Z_FINISH with Z_FINISH.
    set (zc := zd_zcall d (fst dsa) (snd dsa) 1) in *. clearbody zc.
    set (r := deflate_m (dz_s (fst dsa)) zc Z_FINISH) in *. clearbody r.
    destruct ST as (HD' & RC & NF & ETI & ETO & CON & OUT & PRG & HB). cbn [dz_s dz_z] in ETI, ETO, HB.
    pose proof HD' as (_ & _ & Hai' & Hti' & _). cbn [dz_s dz_z] in Hti'.
    rewrite (d_step_ok_true d cl (fst dsa) (mkDZ (fst r) (zr_strm (snd r))) _ (zr_output (snd r)) Hai' ltac:(cbn [dz_z]; rewrite ETI; lia) Hti' ETO ltac:(cbn [dz_z]; rewrite Hcl; exact HB)).
    destruct RC as [Erc|(_ & Erc & Est)]; rewrite Erc.
    + change (Z_OK =? ZApi.Z_STREAM_END) with false. change (Z_OK =? ZApi.Z_OK) with true. cbv iota.
      apply (IH d cl _ _ Hb Hn Hcl).
      * cbn [fst snd]. exact HD'.
      * cbn [fst dz_z]. rewrite ETI, ETO. specialize (PRG Erc). lia.
    + change (Z_STREAM_END =? ZApi.Z_STREAM_END) with true. cbv iota.
      eexists. eexists. split; [reflexivity|]. cbn [fst dz_s]. exact Est.
Qed.

Lemma dend_rc_finish : forall s, ds_status s = FINISH_STATE -> dend_rc s = Z_OK.
Proof. intros s E. unfold dend_rc, deflateStateCheck. cbv zeta. rewrite E. reflexivity. Qed.

Theorem zinst_deflate : forall d, 1 <= Prelim.zlength d <= ZApi.ZH_MAX -> Forall (fun b => 0 <= b < 256) d ->
  ZHarness.test_deflate_pure zinst d (ZApi.z_bound zinst (Prelim.zlength d)) <> None.
Proof.
  intros d Hn Hb. pz. unfold ZApi.ZH_MAX in Hn. cbn [ZApi.z_bound zinst].
  assert (Hn' : zlength d <= 2 ^ 20) by (change (2 ^ 20) with 1048576; lia).
  destruct HI_init as (HI0 & T0 & O0 & Zok0).
  assert (HD0 : DINV d zd_init 0).
  { unfold DINV, zd_init. cbn [dz_s dz_z]. split; [exact HI0|]. split; [exact Zok0|]. split; [lia|]. split; [rewrite T0; lia|]. intros _. reflexivity. }
  assert (Hnf0 : ds_status (dz_s zd_init) <> FINISH_STATE).
  { unfold zd_init. cbn [dz_s]. destruct ds0_fields as (E1 & _). destruct (tuple7_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ E1) as (_ & _ & St & _).
    rewrite St. discriminate. }
  assert (Hcb : 0 <= compressBound_m (zlength d) <= 2 * 2 ^ 20 + 13).
  { rewrite (cbound_eq (zlength d) ltac:(lia)). pose proof (cbound_range (zlength d) ltac:(lia)). lia. }
  unfold ZHarness.test_deflate_pure. cbn [ZApi.d_init zinst]. unfold ZHarness.DSA. change (ZApi.DS zinst) with dstream.
  set (cl := compressBound_m (zlength d)) in *.
  destruct (dloop1_ok (ZHarness.ZD_FUEL d cl) d cl (zd_init, 0) (Prelim.zrepeat 0 cl) Hb Hn' eq_refl HD0 Hnf0) as (dsa1 & out1 & E1 & HD1).
  { unfold ZHarness.ZD_FUEL. pz. cbn [fst]. unfold zd_init. cbn [dz_z]. rewrite T0, O0. lia. }
  rewrite E1.
  destruct (DINV_meas d _ _ Hn' HD1) as [M1 M2]. fold cl in M2.
  destruct (dloop2_ok (ZHarness.ZD_FUEL d cl) d cl dsa1 out1 Hb Hn' eq_refl HD1) as (dsa2 & out2 & E2 & Est).
  { unfold ZHarness.ZD_FUEL. pz. unfold ZHarness.DSA in *. change (ZApi.DS zinst) with dstream in *. lia. }
  rewrite E2. cbn [ZApi.d_end zinst]. unfold ZHarness.DSA in *. change (ZApi.DS zinst) with dstream in *. rewrite (dend_rc_finish _ Est). change (Z_OK =? ZApi.Z_OK) with true. cbv iota. discriminate.
Qed.

Lemma iinit0_eq :
  iinit0 = Some (Some (ireset_s (s_pre g0 5%N MAX_WBITS)), zret0 (ireset_z (s_pre g0 5%N MAX_WBITS) (z_pre (zc_none zstrm0))) Z_OK).
Proof.
  unfold iinit0, iinit_run, HarnessSmall.dpure. rewrite inflateInit2_m_eq. unfold sbind.
  cbn [zalloc HarnessSmall.dhooks mbind fst snd]. change (ir2_bad MAX_WBITS) with false. cbv iota. unfold sret. cbn [fst]. reflexivity.
Qed.

Lemma is0_eq : is0 = ireset_s (s_pre g0 5%N MAX_WBITS).
Proof. unfold is0. rewrite iinit0_eq. reflexivity. Qed.

Lemma INV_is0 : INV is0.
Proof. rewrite is0_eq. apply INV_fresh. reflexivity. Qed.

Lemma iz0_totals : zs_total_in iz0 = 0 /\ zs_total_out iz0 = 0.
Proof. split; vm_compute; reflexivity. Qed.

Definition IINV (x : istream) : Prop := INV (iz_s x) /\ 0 <= zs_total_in (iz_z x) /\ 0 <= zs_total_out (iz_z x).

Lemma i_call_eq : forall c (x : istream) ok,
  ZHarness.i_call zinst c x ok =
  (let r := fst (inflate_p (wans ok) (iz_s x) (zi_zcall c x 1 1) Z_NO_FLUSH) in
   (mkIZ (fst r) (zr_strm (snd r)), zr_output (snd r), zr_rc (snd r))).
Proof.
  intros c x ok. unfold ZHarness.i_call. cbn [ZApi.i_inflate zinst]. unfold zi_inflate. cbv zeta.
  destruct (inflate_p (wans ok) (iz_s x) (zi_zcall c x 1 1) Z_NO_FLUSH) as [[s' zr] asked]. reflexivity.
Qed.

Lemma icall_step : forall c x ok, bytes_ok c -> zlength c < 2 ^ 32 -> IINV x ->
  zs_total_in (iz_z x) < 2 ^ 62 -> zs_total_out (iz_z x) < 2 ^ 62 ->
  let r := fst (inflate_p (wans ok) (iz_s x) (zi_zcall c x 1 1) Z_NO_FLUSH) in
  INV (fst r) /\ 0 <= zlength (zr_output (snd r)) <= 1
  /\ (zr_rc (snd r) = Z_STREAM_END -> zs_total_out (zr_strm (snd r)) = zs_total_out (iz_z x) + zlength (zr_output (snd r)))
  /\ (zr_rc (snd r) = Z_OK ->
        zs_total_out (zr_strm (snd r)) = zs_total_out (iz_z x) + zlength (zr_output (snd r))
        /\ 0 <= zr_consumed (snd r) <= 1
        /\ zs_total_in (zr_strm (snd r)) = zs_total_in (iz_z x) + zr_consumed (snd r)
        /\ 0 < zr_consumed (snd r) + zlength (zr_output (snd r))).
Proof.
  intros c x ok Hb Hl (HI & T1 & T2) T3 T4. cbv zeta.
  set (zc := zi_zcall c x 1 1).
  assert (Hin : 0 <= zlength (zc_input zc) <= 1).
  { unfold zc, zi_zcall. cbn [zc_input]. pose proof (zlength_zfirstn_le 1 (zskipn (zs_total_in (iz_z x)) c) ltac:(lia)). lia. }
  assert (Hz : ZC zc).
  { unfold ZC. split; [unfold zc, zi_zcall; cbn [zc_avail_out]; lia|]. split; [lia|].
    unfold zc, zi_zcall. cbn [zc_input]. apply bytes_okP_zfirstn, bytes_okP_zskipn'. exact Hb. }
  pose proof (inflate_p_pure (wans ok) (iz_s x) zc Z_NO_FLUSH (INV_check _ HI)) as EP.
  set (p := fst (inflate_p (wans ok) (iz_s x) zc Z_NO_FLUSH)) in *. clearbody p.
  pose proof (inflate_m_post Z_NO_FLUSH (iz_s x) zc (wans ok) p HI Hz EP) as (P1 & P2).
  pose proof (inflate_m_post2 Z_NO_FLUSH (iz_s x) zc (wans ok) p HI Hz EP) as (Q1 & _).
  destruct p as [s' zr]. cbn [fst snd] in *.
  assert (Ezo : zs_total_out (zc_strm zc) = zs_total_out (iz_z x)) by reflexivity.
  assert (Ezi : zs_total_in (zc_strm zc) = zs_total_in (iz_z x)) by reflexivity.
  assert (Eao : zc_avail_out zc = 1) by reflexivity.
  rewrite Ezo in P2. rewrite Ezi in Q1. rewrite Eao in P1.
  split; [exact (inflate_INV' (iz_s x) zc Z_NO_FLUSH (wans ok) s' zr HI Hz EP)|].
  split; [exact P1|].
  split; [intros E; rewrite (P2 (or_intror E)); apply wrap64_id; lia|].
  intros E. destruct (Q1 E) as (C1 & C2 & C3).
  split; [rewrite (P2 (or_introl E)); apply wrap64_id; lia|]. split; [lia|]. split; [rewrite C2; apply wrap64_id; lia | exact C3].
Qed.

Lemma iend_rc_INV : forall s, INV s -> iend_rc s = Z_OK.
Proof. intros s H. unfold iend_rc. rewrite (INV_check s H). reflexivity. Qed.

Lemma iloop_ok : forall fuel c size cl (x : istream) uc, bytes_ok c -> cl = zlength c -> cl < 2 ^ 32 -> 0 <= size < 2 ^ 32 ->
  IINV x -> zs_total_in (iz_z x) <= cl -> zs_total_out (iz_z x) <= size ->
  Z.max 0 (size - zs_total_out (iz_z x)) + Z.max 0 (cl - zs_total_in (iz_z x)) < Z.of_nat fuel ->
  match ZHarness.iloop_pure zinst fuel c size cl x uc with
  | ZHarness.IRstuck => False
  | ZHarness.IRdone x' _ => ZApi.i_end zinst x' = ZApi.Z_OK
  | ZHarness.IRerr _ => True
  end.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_ZApiOk ()) [] "#'=up%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10g000OQ!s-$10S11g001PS12O1Q12Q12g001nS13Q11Q12O1g003@S14f4!s2$4PS15Q12f3g004jS16Q12f5O2O3S17g0068S18f4g006TS19g0071S1:g007OS1;g0084S1<O1O1S1=Q1:Q1;!s%1!sB&>O1S1?O1S1@O1S1AO1S1BO2S1CO2S1Dg008YS1Eg0094S1Fg009PS1Gf6O2S1HQ18f6Q1CO2O2S1Ig009nS1Jf5O1Q!sS$;9S1Kg00<KS1Lf6O1O1f7O2S1M!sF%=XS1NQ1Lf7!sA$9O2S1OQ18g00>kS1Pg00?HS1QQ1Gg00?eS1Rf:Q!sY%8O1O1O2O2Q!sF$Q1Rf9Q1K!sA0O2S1Sg00@BS1Tf<O1O2g00@bS1Ug00B4S1Vp-0g00CBS1WQ1Vf=f<f;f:f9f8O7Q!wL$g00DXS1XQ1Vf!sg%EeS1YO3S1Zg00G1S1[g00GMS1\i201xi212x'i223uc0i232rcn1011200003201211221012300pB10!s+Oi242ucpB1124!s+$0i252cl!s2$5i264size!s4$6i271!sQ%7S1]i284fuelpB0128!z9'!zO%Q!zJ,Q!zE%Q17Q1DQ1IQ!x?'MQ!wb$Q1SQ1Tg00GjS1^!vq&HIS1_!sC$P!wU,;!wp&9!z&%`!ws1:!ws&!sD&a!wv'bQ1TQ!t#%!sw$bQ1GO2S1cg00I0S1d!u$'8Q12f0!uD$0!s4%!ws%IUQ18f1f0O2S1eO1i291y!sM$9!sS%S1f!s}$bg00J3S1g!sa$bO2!tH'!t#0G!}I$JMS1hQ10!tK'!sR%T!sP0!s1-0Q!s|&Tf0O1O2!tG'iQ1^!uv$!sD%GO2O<O<f0O4Q!uW$K2S1j!v],!v?$:!v?%kO2S1l!w4$KTS1mQ1E!ul$GQ1lO2!zi%!v|'lO2S1nQ1lO3O2!sO$FQ1l!t>$!sO'nQ1GO3!wY1<!t@&;!t@%o!sD%2Q!ta+>!x@&!#3D%pO2S1qO2Q!t\0q!t\3qO2S1rQ1q!t\/q!t\0r!t\6?!t;&=!t;%s!t\&g00KnS1tQ1=Q!#4Z$u!tH'=O2S1v!t,$G!sB$!s?'CO2!|R/S1w!sK'!sY$xQ!}x$LVS1y!s}%f1O3pB0!|~$:2Ha!x-$:S1zQ!sS$!sd'!s~/!sF${!uU'Gf!tM%fB!sL$Q1UQ1Vp-0Q1WQ1VQ1^fDfCfBfAf@O7Q1Z!s{$\!#3,<f;!s}&D!s}%E!tK%-0!s%%!zU-2!{o+M:S1|g00MZS1}g00NFS1~g00O2S!zm$g00O[S21!s1%PD!s-&e!#8l$2S22g00QCS23!s@%QlS24Q24!}T%1S25O2S26O3Q!su$Q!sp$Q22Q!sW$!sO+2S27O3!s;&1^O2S28O3S29O3S2:g00RKS2;O2Q1|Q1}Q1~!su<25O1S2<O2S2=O3S2>!sP'6Q!st%?O3S2@Q!st8!sk+<O1S2AO2S2BQ2@O3!sU9=Q2:!sB&g00S7S2CQ1}O1O3!s$%Q11!s6$g00SWS2D!s[$!va&T5S2EQ12f3O2S2Ff6Q!s5%!vN$GO4f1!sQ%!s=&4O2S2Hf!s5'6O2S2IO4O4g00TSS2J!#>b&U1S2Kg00UUS2L!s;'V@S2Mg00V_S2NQ2Ng00W?S2Og00W_S2PQ!sQ&Q2MQ!sG$Q!sB$XCS2Q!sB;gS2R!sB:YKS2S!u]%Z6S2TQ!#4v%S2Ug00ZYS2Vg00[@S2W!sL%[cS2X!s1%\FS2Y!yt+ZQ!s>$Q2Y!#?x,2[O2S2\O3S2]!uw$\kS2^O7Q!t_9Q!tZ$!so&1;Q!t,'1S2_O2S2`g00]KS2aQ2]O4Q2^O7O7Q!uo<^2S2b!sB7f8O6S2c!tTB`Q2aQ2U!t7+O7g00^VS2dQ2NO1Q2K!sd9!wj8!tt:!tQBUQ2VQ!wA$!v3'!|=$e!s4'>O2S2fO3S2g!tu&!vxG2Y!vx/hO2S2i!ub$g!vsCQ!vn:9O6S2j!tJBi!vn4Q!viC!sv>g00_8S2k!wq'iO3S2l!vN$!t1'!t,,!u+9:O6S2mO8O8O8g00_[!sL,OO2S2ng00`=f0f2Q1gg00`oS2og00aOS2p!#;4$!s6%of0f2O2Q2pO3dg00b[!|V%f1O3O4S2qi2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1pB012>i2?4__x!#?\$?i2@4__x3!s4$@i2A4__x4!s4$Ai2B4__x5!s4$Bi2C4__x6!s4$Ci2D4__p!sz%Di2E4__p!sz%Ei2F4__p!sz%F!#9}=!#>Y0Rf1!#5j$rO2S2s!#><$f4Q2r!#>Y%f6!s:+1GO3S2t!#>4$!sk$!sW+6!sW-8!s:+!#?$+8Q1Pf6f7O!#4I$f;!#Gs712>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$Ff0!#=_5HfGfFfEfD!#=_GQ1FQ1RfF!#BI%E!|a%uO2S2v!#AI%!sG$G!#A4%!sG&wO2S2x!uE%9f7Q2wQ2u!tG$8f:f;O<i2G7__arith!y%$Gi2H2H!#Eg$Hi2I1H!s1$I!#G?$n20010!s#$12!s/&i2J7__sat35!sh$Ji2K!s7&6!s7$Ki2L3z34!s3$Li2M3H!s3&Mi2N3z33!s3$Ni2O3H!s3&Oi2P3Hm0!s3$Pi2Q2Hm!tW$Qi2R3Hto!s3$Ri2S3Hti!s3$Si2T2HX!s2$Ti2U2Hs!s2$Ui2V4Hc3!zA%Vi2W3Hc!#L<$Wi2X2Hb!s2$!s_%!{F%!uu%!{D%!{<%7Q10Q1]!#LlaQ24!#Em$O2g00c:S2yg00cXS2zQ1`f;O2Q2zQ1af:!zO$2oQ1gQ2of0!~b'Q2y!sH$N!#IW'f<!s[&kf;O2O2f0O3!s_$!sU/pf>O2S2{!s3$K!#HX+2|f=O2S2}!s^&!zc+2o!s2%O1f1g00d5S2~Q2~!ug-O2S3!}n%!sN%g00dUS31Q1Vf@f=Q2pO4!sX1!sx,!t,-g00egS32Q1VfCfAf0O4!sD1g;S33f2g00gXS34O2S35g00hlS36Q1V!tm$j>S37f@!v5&A!v5$0O3S38!v&&!st%Q33f2Q1YO2S39!t41kPS3:!tR%Bf1O4!}\%fF!#H<%1Q38O7g00leS3;!s[$n!{n'!}d$g00n7S3<Q1Vf2O2S3=!sF1!s41Q!sj5100i2Y1pi2Z3is'i2[2bs!||$12Y!||%12Z12[!s:&0!s:'Y123Q!v%%=f<O3!sz1!#3_Ei2\5EcondpB112\f1!z$6;!vq$=!z$&of<O!u[$>Q2pO3g00oIQ2{Q2}!y[%E!sh'{!sF$!s4'}!s4$O2!sG-zQ1sf?!#:n%!s;-K!#N~'f>!sD+!zZ+~Q!z80Q!z3%Af>!z3KQ!z-%DfB!z-2Q35!vj&1Q37fA!uu&B!|;$3?!yk%@!yk2!ya/Q!y\%DfC!y\-GfE!s8%Q3@O7Q!yW8Q!yHW!y6L!#P6E0!wE-!uk$?!wE$A!wc:@!sD2!#5e$!xG,!#8}$!sC&8f2f1!#RQ&S3AQ1e!sO,!sA$!sO$S3B!sI%Q3BQ18f3f2!s['g00ol!sz%f1!#9{/!s-%0i2]1!#8o$]i2^1n!s1$^S3C!ti&3!#=8$]!s+$^S3Df0Q3?fDf2!to$!s2$O2Q3CQ!sA$!u[%D!xf%EfEf3!sM&EfEO2g010LQ2~Q2~g010jS3F!xl%!#5r,GQ1!|2$Hg0124S3I!sS%2QS3Jg013mS3KO2S3LQ2og015:S3Mg016PS3NQ2pO1g017]S3OfE!s2$8jS3PfHfEQ1:Q1<O1!s-'O4g01:;S3QO4O3S3RQ3Lg01;LS3S!|7&3S!{x-g01;lS3TQ3IQ3JQ3K!{<%Ug01=>S3Vg01>LS3W!sC/X!#:P$1>iS3YQ3XO1S3Z!tG$@9S3[!s8&\O4i2_1rpB212_S3]Q3H!}m=f0!}`MLfJ!}`AI!zs&J!wx%^!u,%_!}`ELfK!}`-OfM!s8%Q3_!}`~!}``!{@$Yg01AE!x}$2pfCQ!#ds12xO!#^O&2v!#7R$`!#?e%!v@&a!#Fn$3`!s[$TfJ!yg-!sV$bQ!#d`=fQ3`!sb$g!yu$`O2Q3a!#cZ0Q1Pf0!sy,!s>%S3c!t;&O1S3dO1Q!#dKNi!u6&Q3d!s^'!sa'24!sa&3cg01BVS3efJ!uN+!#e%&J!uS$<O<O<f<O4S3fQ3bg01C:S3gfKO1!#`-&TfK!}|%h!#cJ+H!~s&G!u3%iO2S3jO2S3k!#Kr/3jO!#cM0!sK%lQ3j!#cM,3j!#cM-3l!#KK'S3m!#cP+I!tA&H!tA%n!sG%o!t&$!te'K!{`&I!sJ%pO2S3qO2S3r!te1!#e42!sK%sQ3!#e4-3!#e4/3s!te-t!te,LQ3^!s;%u!sv$uQ1wQ1zQ!#cL-O!yv$fO!#cL%8Q!#t:$QO2!s8$fH!sN&QO2S3vQ18fR!sQ&!s%2!#_E'?!#_V$!#_5'!#_/&Q!#_&,Q2Hf2g01C_S3w!#71$!#^s,Gf3Q!s=+O4Q!#^_%!#UjVQ2fQ2V!#\-+!#]2%3x!#Ug3!t&W\!t&$Z!sr&S3y!su`3xQ2Vg01D=S3z!t-$!#_c$=O2S3{g01D`S3|Q1AO1O3S3}!tE+~!tEdaQ2e!v04!uq@eQ2VQ!tR+!#Y$$O8Q2nQ2q!#Wz$!#Wn$!#We$!~x$>!s+$?!s+$@!s+$A!s+$B!yb48f3f!#r}$f5f3O2S40!s;$!z8&!#V?$!#>%$D!#vL=!#UW=f0!}E&R!}E$41!}x&!s5$fTfS!{n&UO2f=f?fNfOO9!#S~$!u&$!#SsC!#Sh$!#S]$!#SV$!#SO$!#SH$!#SA&`4cst!#<v$`!#SH$f?Q3fQ3bQ!#5?%3hQ3kQ3mQ!#3U$3rQ3tQ!~-&!#p1$:!#dF%2YQ2hO1!uF%2O1S4!vX$4Q!#p@'43O!#p@'9Q1=!s7$S45!#pK146!#ok&y!sK%!#p;+!ul$:S47!#p5/!sh0!sF$8!#3s2!#3A$Q!x/$S49!tT$!w7$P!t~%:!sk$fJ!#3t%SO2S4;Q18fT!sY&<!#\o6!#lA4!s/%7Q28O3S4=!#lk&!#4;AFf2Q!#465Hf4!#46-S4>!#49C!#fhx3xQ2eO3S4?!}[+!#cF86O6S4@!#f'=!t@?4?g01E>S4A!#d_-!t797O6S4B!#f0b!#3M&!#74nf!srJ!#64-!tqFz!wN${Q3|Q42O1O3!#6|&4C!#5S_D!s+$E!{D7!#e/20O2S4DO2f4!#>F'4D!#ah$5!#dF%f1f!s/&5!sL%DQ18f4!|k$S4E!#6&W!#dO%!#Q/$12f;Q1G!#Pv$!s3%RfU!~&&T!~&%FO2O3!#6]%!s9&GfVfUQ4Ff<f?fAfPO:!#6JZi2a!#c:%7!s7$ai2b!s7&8!s7$b!#6l:!#6d-!#6bK44Q46Q47Q!#5%7!#4w%N!#4w,H!#4w&4;Q!#4cG6Q!#4U>!#3y~!#3y?2f!#3y%I!|^'!#3^\IQ!#3Y/!#3>f\!#3>/S4J!#45e!#3AK!#EGE!#AP'!sr+!#3-~!#3--2!#3-$KO2S4L!#31-K!#}]$4M!#34+4!#34&!#3Z%8f5!#BA$!#31i9!#31-9Q1RfVQ4G!~}$4F!~q%Gf:!~q$1!~q]!~f%!~[MO8Q3RQ3LQ1Eg01EeS4NQ3UO1S4O!vJ$!#M1%!#D0$Q3ZO2S4PO2!vc$P!#T'/4Q!#_1%12Q3\g01G8S4RO3S4S!#O&&NQ3VQ!#ZC'1O3S4TO1S4!t>$VQ1P!#3E%GO1O1!tA'YQ!sK%WO2S4XO2O3S4Y!wF%!t</HKS4ZO3S4[Q1EQ4Y!u4/g01IVS4\!sp&]!u6&]!u61^!u6,1KQ!tc%_Q1PQ3iQ4]!#7n$!yo%PQ4]Q!tZ$2S4`O2O!#a%'!s2'212_Q3IQ3LQ2oQ3MQ!#^^%Q3OfFO1Q3PfIfF!#^T4Q!#^O$!wW%Q!wJ%!vw%!vd+!vG/!#Sj$4aQ!v7'b!v7&!u|&b!s+$!uO-!uG&n!uG'!u45!#^:,!#]g2JfHQ4WO!#]h03Q3[!vv&cQ34O2!#]x$Q!#`:-1O3Q4UO2S4dQ37fGQ4aQ4WO3S4e!#oR2Q4cQ1Y!#sM%!#^3/JfIQ4d!#^4'MfK!s9&Q4e!#^5<<Q1VQ4cO2!#^==1!#^=8!#hOF1Q4N!u^,2O3O1!|E7Y!{\,3O3S4fO1O2S4g!zG&g!zG/!|T-[Q4fO1S4hQ4R!#3A&!|T34O3S4iO1S4jO1!y0,K!|Q2i!t@%k!y=%l!|N04hQ4ZO3!yB$l!u504\!s`$S4m!tx&m!tx91KQ!tM+K!tM,4m!|D2mQ!tP$2!z35!tC/k!t;&k!v5=!tc$n!v5>5O3S4oO1S4p!v5/L!|?%q!v8-!sK$rO2S4s!v;%t!v;1n!v;,t!v;4!sc$u!t~&u!v;=p!v;/!tS$Q4u!v;2uQ!tP$!v;2!}F>NfLQ4r!}F8!tf$v!}F;5O3Q4pO2S4wQ37fKQ4qQ4rO3S4x!}F5v!}F:NfMQ4w!}F+QfO!s9&Q4x!}FCv!}F{0!}1?6O3!{l%y!ww&y!yw<!sZ+7O3O1S4z!z%>8O3S4{O1S4|!z%/O!}82{!tJ%}!y{%~!y{1z!y{,~!y{4{O1S5!xy$FQ50!y{=|!y{/!tM%50!y{150Q!tP$!y{4!|k/!t>$1!uh>9O3S52O1S53!tA%4H!u_,!s?%4O2S5!$Y{$56!ub051!ub+56!ub3!sc%7!ub&7!ub<!tG+:Q57!uY27Q!tG$!uY0!|T>RfPQ54!|T7!t[%8!|T;9O3Q53O2S59Q37fOQ4HQ54O3S5:!|T458!|T:RfQQ59!|T+UfS!s9&Q5:!|TB58!|T~!{o4:O3O!y&?;O3S5;!{Z%PQ4!{`-!s<$2O2O3!#C<0[!s@$!x{+!s|8<O3S5<O1S5=!|j/SO1O1S5>!t3-!#iB$5?!x{%!yl2!sh$@!yl&@!yl==!|P/!t3&AQ5@!yx2@Q!t6$!yx2EQ4NQ3O!s^%!tN,5A!tF%1GQ5>O!#B@@VfT!#4`/=O3S5BO1S5C!z_8!sA$D!z_;=O3Q3V!sL$O2S5EQ37fSQ4GQ5CO3S5F!zd5D!zd:VfUQ5E!zd+YfW!s9&Q5F!zdCD!zd{M!w6&U!w61!x'%VO1O1!w?+!yL%!s:&!xc&!sS-W!sS6!s:+!ws<ZfX!ws0AO3S5GO1S5H!ws8!sA$I!ws;A!ws&G!ws%JQ37fW!tZ&X!#7r$HO3S5K!w|5I!w|:ZfYQ5J!w|+]f[!s9&Q5K!w|CI!#3b}!w@-Y!w@6Z!s:%g01JhS5!$,A%KDS5M!~_,[!}R%N!#=|5DO3S5OO1S5PO2O2f]O2S5QQ2pQ!#Uy%!$1f&5M!$1f/F!$1K$S5R!~/'F!sF&!sU+!$1l+!sI%S5SQ5R!sF,3!$Km'!sF%g01Ka!$1w%0!$1w6pB012]!s+$^S5!#u8$2Q5SpB!$1m,5Uf0!up,\!up%V!up6EO3S5W!{I%S5Xf^Q!$h54^Q5V!{i%!s8']!wQ&\O!$lv+5Y!$&W%a!t<%ZO2Q18Q5Y!sr$TfaO!$&W05[!$&W@5Y!sb$g!uT$YO2Q5Z!sK/!$&?$!t:&\O!$&?UaO1Q5\!$&?=Q3efa!u1+!$&:&aO!$&:+SO4Q5[Q3gfbO!$&2,b!z^%!$$H&_!vL&^!vL%S5]O!#\d0!s7%!#9H$Q!s7'S5^Q5]!$$B,5]!$$B-5^!$fP5`!t8&_!#4d+!tV-b!x}&`!vS%_O2S5`!tY3`!tY3`O2S5aQ5`!tY/`!tY0a!tY6c!t;&a!tY0!$%x6f!y?$ff!#z;%F!zv,eO!#G5/!zs+NO3S5!w'$S5cO2S5dfgO2f_!sw&h!sw%i!$f@A!#gn17!#u\,8O3S5e!#uSIHf2Q!$bS&FO4!#h>~!#h>>Z!#h>$5f!#gM-!s}X5f!#h>02c!#h>G!t8:j!$%tC4A!$'0&!~}'S5!$^6-!#gs^`!#hg/S5h!#i^fZO!$'qO!$^O$eQ3xO3S5i!uf$!si'!$+#`!#iP/B!$[p@!~C$4Lf5!}|%4Mf6!#@f%f8Q1Ff2!#Fa08f6f5O2S5j!$+}$5!}R'f4!s>%kf6!$%-0!s+2!$[DB!$[>3!#T09RO3S5l!y+%m!#3z&f7!#j8-7Q1Rfk!#3;%i!#54$n!#HN$K!s9-ofjfkQ5mQ5nf8fKfTfVO<!#jS_!#jGB!$ZA$IO4!#>-%2pQ5QO3g01LAS5p!s9&!#Bc&!$VN10!#D>4!v3+FO3S5qO1S5rQ34O2S5s!#DN5F!#DN%q!v\%tQ37f\!vE&]O1O1Q3Y!sD%3S5u!#DS4r!#DS9_f^Q5t!#DS'bf`!s9&Q5u!#DSBr!#DSyi2c1!$]6$cg01L]S5vQ3[Q5WO1S5w!vC$g01M?S5x!#:U&!s<$3!u`$!sG%O2Q5sQ2oQ!sJ+!w:/GO3O1!sY%!wu71!wG6IO3S5y!#QT/!s9$z!wW%{Q37f_Q5_!wN$z!wN%|!wN43[!sC$S5}!$Z2$5~!wY5bfaQ5{!wY+efc!s9&Q5|!wYC}!wYB!#iJG!vN5H!vN+S60g01MbS61Q5yfF!#?I+X!tO${O2Q1YO3ei2d2E!$j-$df0O1g01O4S62Q60O1Q5vQ!uy&!wg,!s7%3Q5~O2!|33J!#jy$!{%&!xB8K!sI'!xB;!w/4ffe!xQ0M!|r%!sx+MO3S63O1S64O2S65!wY+ifg!sc$65Q37!#AU'dO1O1S66Q3YQ!s]%7O3!wwB3[!sQ$!w|3!wn[L!uz+S68fAf0!#Rx%!#YR&64!#X0$66!#7D%67O2S69!#Y+6!u9%:!#8z$6:!#Y+;!sz'!#7F$!u{$Q6:!#Y%06:Q!t3$!s$&!tb03VQ5bO1S6;O1Q5d!#Z]5!sD$<!tW&<!tW=;!tW/!#EG$6<!tW2<Q5c!tU,!y>5!y1&hfg!y10O!y12OO3S6=!~Y$6>!y-+kfi!s`$6>Q37fe!y-&f!#7E&!sW$!y$=!#`$M!#^e1PO3S6?!#H0$!#H?&g!#H?0!sE$2!xV7!sl+QO3S6@O1S6!#]I%6A!w2<3VQ6@!t?+!w7$h!w7%A!w72A!tR-@!tR&!xs,!xU/lO1S6B!tI&B!tI?5l!tI'5oQ6B!t@2BQ5m!xODlfk!xO0S!xO2SO3S6C!xO%D!xO+ofm!s`$6DQ37fi!w1&j!xO+C!xOf!wa7TO!}C$E!v;&E!v;?!s[+UO3S6F!wk1!vW%4\Q6FO1S6G!vY2!#C;,!s`$!}f5!t11VO3S6H!t11m!t1+HO1S6I!t12I!t1-H!t1'!wo>pfo!wo0W!wo2WO3S6J!wo%K!wo+sfq!s`$6KQ37fm!wo&n!wo+J!}@l!v/1XO3S6L!v/1o!v/+L!uf$!#xC-!xR-YO3S6M!}j0M!v>+5LQ!$n]%!s%$5M!sg$!tJ1ZO3S6NO1S6OO1S6PO2S6QQ5MQ6PfrO2S6RO2S6S!sc'NQ!sN%TO2S6UO2S6V!sS$TfsO2S6WO2S6XQ2pg01OMS6YQ!#Fv$!s:$O!$oX,6V!$i?$6Z!s7'W!s7&[O2O2g01OfS6\p-0Q6Y!#L?$g01PHS6]f0f!$^e&!%D]&6^g01PfS6_Q!$qI+!uj=[O3S6`O1S6aO1S6bO2S6c!u=$b!u=%dO2S6e!uj-!sN$fO2S6gO2S6h!sS$fftO2S6iO2S6j!uV3h!uE&k!s7'i!s7&lO2f0O7i2e5lemm!%@G$eg01Q\S6mQ6VQ6WO2Q6YQ6Z!sv-S!se&n!s7'U!s7&o!vN&R=S6p!#Od'i2f1!#M}$fi2g1!#N6$gS6qg01RlS6r!sP+!#c?%6YQ!s;'!s2$YO4S6sO4S6t!$7M$SSS6uQ!s_112f!s_2g01TE!#Q:+6]O4S6vO4S6wO4S6xQ2^g01TcS6y!so7Yg01U!~1$6YO2S6zQ6sQ6wQ!sT'!sK%Q6z!s+$vQ!y8'Q6^Q6_O4O8O8S6{Q6k!vY-e!vH&|!s7'g!s7&}O2S6~f0Q6lQ6lg01VCS7!u?,W6!s1,lO3S71Q6lO4S72O!#TE$eQ6mQ6SQ6U!ww&n!tD-Q!t3%7!$ro&6R!s7&4O2S75O2Q6pQ6qQ!v~$Q6uQ!v;$Q6{Q6!#}d'!s_%c!yr&!s4%d!s4$O2S76Q6}O2!sa$|Q76f0Q6}Q6}Q!u9'Q71Q6}O4O6!uW%Q!u/2QQ6R!yQ$X\S77Q1EQ75Q6oO2Q6[Q77!s4%!s/$3Q74Q5TQ!#g|$GQ6b!#gL5t!#6-%rO1O1S78!#7I$!sD's!#5-%!sD$!#4N$S79!#gX%w!sY%:O2Q18Q79!s~$TfwO!#gX07;!#gX@79!sb$gQ12Q79O2Q7:!#gX4!t:&<O!#gXUwO1Q7<!#gXAw!u1+!#gX&w!u6$!#gX$iO4S7=Q7;Q3gfxO!#g[,xO1O2S7>!#f-+u!vR&t!vR%S7?O2S7@!#f-/7?O!#f-0!sK%AQ7?!#f-,7?!#f--7A!$h}+7B!wj,v!t>&u!wj'S7!$xd$!t_'x!xQ&v!t_'DO2S7E!t_1D!t_3!sK$FQ7D!t_/D!t_0F!t_-G!t_,y!t>&w!t_,H!t#$!#gm6|O2S7IQ18f|!$]I$7!$]c%!#8M2dO3O1S7KO1S7LO2fu!sg&~O2S7MQ18p+01@!sj&Nf[!$p%$!#KC0!ss+gO3S7OO1S7P!#Go-~O!#Go/7O!vN%Q!#Gr6!se%R!#C,$7R!#C,;!t0+K!t0,7R!#>Z07RQ!t3$!s$&S7Sp!%>38!%O0CAO1S7TO2S7UO!%PN'BQ4=O3!#j63S7V!$`f<2GO4S7Wf!sA2I!$`j-f6!$`v/7X!$n1`eQ2a!#eM&\!%L3,>!wL%Y!$\'+7Z!#iMZ!#k^A4AQ7Y!#j_-!t6C!$SHD!#i2b!tc$2\!#i2P!s[%!$nZ&S7[!#i#&!#i%_C!s+$D!zZ:5Q12f0Q1P!#hE$!|@&Hf7O2S7\Q!$nJ$7f5O2S7]!}s&!$7e%1G!s=%^!#hg=!#hmH!%E3%!#hg$!#HA-iO3S7_O1S7`!}a,Q7`!~X%p+01A!#9Y$a!}`%!s8-bp+01Cp+01B!#4C%!so%cO1S7df@fDfkfm!#hd+i2h2O!#h8$h!vP$!#hpsS7e!#hs&!#=w'6bfsQ!#:B/7>Q7@Q7BQ!#8^$7EQ7GQ!#7177IQ!#6u$7Lf|O2fuQ7MQ!#6C'7Sp!#n];!$`#6!#3|'5eO3S7f!#w7<!#38E!$m0|\O3S7g!~K1!s}V7g!#vu1j!#uUF!#4p\m!t]BYQ4AQ!#w/M!#4pP!#7gA4A!$b<,7h!#3|oB!#v,F!%R2+f6!#@E'2r!$l]$7!#=3$5Q12f1!#uj$6!#4W%f:Q1Ff!$Dt/S7i!#vN$!$`r%8!sx%Ff5f6O2S7j!#4[j!s+$!#vP27!$'X'f:Q1GO3S7k!s6,R!#4<$7b!u5$7`Q7aQ!#4V/7df;!#4H&O>!#4F$!#4@~S7l!#v5,!#K;-f!#4Cc!#T|$!#D$$m!#4L8!xv6!#@k3!#@[-Hf6Q!%g2$!#@Afl!{X+n!#?~|2i!#?~~!#?~Z`!#?~2!#?Q~!#?Q25kO3Q!#?A$!#?8'8O2Q!#?-r!#J/+_!#Ea$o!#?%-o!}341NQ!#>[$pfHfbfkfmfU!$$A+!};~7q!};66fft!#>Wdmf}!#>Wa7Q!#>I>!#K+-!#Js%!$6_,!}l'3!}lK!#>u|`O3S7r!#>udr!#>uWn!#>uy2i!#>uQ!%<ca!$7H$!%-@4!#>r~!#>rB!#T=%Rf1f4O2S7sO2!#?',7s!#?'95!#?'%7iQ!$64$8f5O2Q!#>^~1GQ7o!tT+8!#>^%t!s6,Rp+01CQ7a!th%!#4Q,B!s@&pf9!#4K&!#>^~!#>^+u!#4I+!#X6%!$5u,6XO3Q!$5pD!#rO$xfvfuft!#s1/\!#s11\O3S7vO1O2Q37fr!#Z~%s!#rs&!sA$!#rs^!v>$c!tW%fs!tY0[O3Q6aO2S7wQ37fqQ78Q3YQ6`O1O3fpfofnfmQ77!$W:$Q7w!#\c$!$Vf/!s<$S7xO1S7!$hQ%!#A<%!s9$z!#Ev${fXQ77!sC&6b!sN+6fO2Q7eQ7qO4Q7{eO4Q7l!{&$yfsO2eQ7u!s4$zft!s4$!#8j1!#cP0!vt/]O3!#az&|O!|E1!s7%!#aw-|O2S7}Q7|!#aw-|!#aw/}!$J`5v!tC3^!tC'O!}b%!#c]/!sO/_!tl,~!tl3~!tl3~O2S80Q7~!tl/~!tl/80!tl6y!tC3`!tl:y!#a#%x!ta&81!ta2!s7%!ta-8!sM$2Q81!ta-81!ta02!ta6!%bQ&y!tV8|!{a&z!tV'3!tV33!tV33O2S84Q83!tV/3!tV04!tV6}!t8&{O!$OaA!#YQ$2!#f1%A!%Ra+Pf7f9O2Q1Tp+01EO1O2fy!sZ,C!sZ+D!%S'$_fN!#fb=kO3S85O1S86!#fb,!so%!#fe/85!v8%7!#fe6!sh%8O!|j$88!#fe;!t3+K!t3088!#fh088Q!t6$!s$&!#vL+!#:<>!s%8!$Q~:!#g:4!s%77TO1S89O1S8:O1S8;O1S8<O1S8=O1S8>!x2&3S8?!#Zw3!t018>!sN%@!&7w/8=O2S8A!s:1<O2S8B!s:1;O2S8CQ28!&7g&!&7m%!&8K7!u['!tc+!tD+!t9+!t-+8C!t~:9!t~%D!sE&7U!tK4!tM:!tDQ!t;%:O2S8E!sC'!tB'2>!$Vk$8F!tEO!wH+!tNG!tC+2BQ!t53!#HT3!s;&!#l{7!s+/EQ12f<O2f7!#ls,4!s>&;O2O4f!sR19O2f5!#m;-f1!s~<=O2f8!s~-=!s2-3!sP0:O2!#n90!#J/~!#J/?2`!%]z&?O2S8GO3S8H!#FR'!sl@!s]%@O2S8IQ2aQ!s^+!#JoY8HQ!%PPF?O6!$YUG!%F]|iO3S8J!vCN2YQ1?!#7I$K!vH$J!vHbJ!vHH@!vHx!t:9AO6!#\XG!z32;Q2[!v7%L!#us'O!&>1RB!tJJ!&>-O!v3gC!tgC!%dq%!yp+!v3+!#ZE$8M!v3]D!tJJ!&A;j!#{>%8IQ8KO3!|?$!#{O$ZQ5g!u=+!#`@b!s},!&Dm'!yV&NQ!#|N,!t5`8M!#}],iQ8N!s}M!#dJ[8N!#3UG8N!#X3Q!stAL!u_,8G!v^l2i!%Rsl8G!sr$!#e{3!s[@5i!$id/!#Z-+!s$/!#Z:^i2i4__x7!s4$ii2j4__x8!s4$ji2k4__x!$Ci$ki2l5__x1!#Su$li2m!s5$!$[q$mi2n!s5$!$DD$ni2o!s5$!&F{$!&@O$!#[H/i2p4__p!&?i$pi2q4__p!&?k$qi2r4__p!&?s$r!#He]!#\804f6O2S8OO2S8P!#Z=%;Q8O!#Mp-OQ1GO2S8Qf=!#Jt$!si$!sU+=!sU-8Qf?!sJ,fA!sI&2Q1Rf6f:O2!sO&fB!s@,!#Nf'!sY$D!s?&4!sY%=!sY,EQ!&IK&8Q1Pf?f@O2Q1Pf6!$m71!#L7$f>!&:C$!su&@Q1Pf;f!%5i+FQ1G!sh%Ff!%5\1!sW,>!sW'8!su%Q18f@f>!tR+;f<O2f=!$n-?!s+M!#_THi!s+$j!s+$k!s+$!&l1$m!s+$n!s+$o!#_~4!s+$p!s+$q!s+$r!#`8%Rp+01F!#Wz2mO3S8RO1S8SO1S8TO2S8U!#Sh%!#TD$U!vZ$!sf&GQ1NQ!sQ%VO2S8W!sQ0WO2Q7kQ7tf:f8Q8TQ4\Q8RO1Q8!%+%,8RO1O2!#Rb+E!#Rb$K!s5/!t9$!t~&Tp+01JO1f>f<f9f;f=f?fAfCfDfHfLfofqON!#amY!%[z%i2s3z!&L1%si2t3H!s3&ti2u3z!&L\%ui2v3H!s3&v!s+$!%h3B1!$Ex2!#^n$!$El-7y!#T-$!$C-'eO=Q6jf0O!tQ%I!$Vd7!$Pn0g01Y7S8X!$ll2ZO3Q6!~P$YO2S8ZO2Q5MQ8Zfr!t@$!sb'ZIS8[Q1VQ!sM%\!sC'8\f!&jq%WQ1VfvftfsfrQ8YQ37fp!#YZ%q!#cO&6N!#cO$S8]!#cR[e!$YI=!tI%O4Q!t-_i2w2K!#6u$wi2x2K!#7I$x!y>21!y>/012Ii2y2K!#8+$y!sREz2K!#8g$z!sR+1!sR3i2{1!z=%{i2|2E!sc%|f0O1Q62Q68O1g01[\i2}2N!sC%}f0O1i2~1en10212c12_01021112~1012^!sv$ci302r!{G$30i312N!t[$31f0O1!s`2012~11!s`+!sZ%Q5MQ5Xf^O2!zDB!%:;$!yR$f[O2g01\8Q12Q!%9{+Q!$sO4OO1S8^!%>P:D!$y$%!$F-$8_Q37fZQ5NQ5PO3S8`!$tJ38^!$xr9]f\Q8_!$_B'`f^!s9&Q8`!$oFA8^!$t?@S8a!$xu[!{I:2!u%%[Q5PO4Q!t-_i322T!zi$32i332T!xl%3!zuD342_H!sR$4!sRBhi353END!sS$5!{J=!t#'63OUT!sS$6!sSE73HI'!sS$7!sS?212_i382ST!zs$8!vu-!&PD3]!&EVLKfI!&EV@HQ3pf0O3S8bO!&EJCKfJ!&EJ,NfL!s8%Q8b!&EJ~!&EJ^e!&Sj%!&EF$O4g01]I!s4'3O6i393Ec2!w:$!&4}$Ii3:3Ec1!s9$!%qy$I!x,$9!s+$:!yb?212\!xf$\Q!#w#$3>g01^YO3Q61Q3Of<O1g01_9!%Ld%<!#tO02|O!#t?'pO2O2f6O!#mZ,XQ1V!#CS$YO3e!t6%n0112c01!vW%f0O1!tT'212c!}R8!&Xm$!#5<$9O2!&`J&8X!s7'!&`Q%~Q3G!z50!vg$<f9Q!&WS&!&PK1!zF??f=!zFA<!t`&=!&`_$S8c!zME?f>!zM-Bf@!s8%Q8c!zM~!zM>!uE%9f8!&]cU!#6F,!uE$Q24f>O1!'6[0!slE!y+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$!&gaAi3;2I!#6B$;i3<1f!s1$<f0O!sY%8o").
Qed.

Lemma lv_fin_output : forall flush s2 c r,
  zr_output (snd (RefInflate_runA.lv_fin flush s2 c r)) = arr_slice (ic_outbuf c) 0 (ic_next_out c).
Proof.
  intros flush s2 c r. unfold RefInflate_runA.lv_fin. cbv zeta.
  match goal with |- context [if ?cnd then _ else _] => destruct cnd end; cbn [fst snd zret_of_icall zr_output]; RefInflateSafeH.sacc; reflexivity.
Qed.

Lemma inflate_p_out_same : forall a s zc flush,
  zr_output (snd (fst (inflate_p None s zc flush))) = zr_output (snd (fst (inflate_p (Some a) s zc flush))).
Proof.
  intros [b g] s zc flush. destruct (inflateStateCheck s) eqn:Hc.
  - rewrite !(inflate_p_check _ s zc flush Hc). reflexivity.
  - unfold inflate_p. rewrite (RefInflate_runA.inflate_m_W0 HarnessSmall.dhooks) by exact Hc.
    destruct (inf_loop ivar_ref flush (RefInflate_runA.W0 s zc)) as [stop [s' c' r']]. destruct stop as [|rc].
    + rewrite !RefInflate_runA.inf_leave_eq. unfold sbind.
      destruct (RefInflate_runA.lv_cond flush (RefInflate_runA.s_rest s' r') (RefInflate_runA.c_rest c' r') r').
      * rewrite !updatewindow_dh. cbn [mbind fst snd]. unfold uw_pure.
        destruct (is_window_blk (RefInflate_runA.s_rest s' r')) as [b0|]; [reflexivity|].
        unfold sret. cbn [fst snd]. rewrite lv_fin_output. unfold RefInflate_runA.lv_mem. cbn [snd zret_of_icall zr_output].
        destruct (RefInflate_runA.lv_pre_fields (RefInflate_runA.s_rest s' r') (RefInflate_runA.c_rest c' r') r') as (_ & _ & _ & _ & F5 & F6).
        rewrite F5, F6. reflexivity.
      * reflexivity.
    + reflexivity.
Qed.

Theorem zinst_ok : ZHarness.zapi_ok zinst.
Proof.
  constructor.
  -   cbn [ZApi.d_total_in ZApi.d_total_out ZApi.d_init zinst]. unfold zd_init. cbn [dz_z].
    destruct HI_init as (_ & T & O & _). split; assumption.
  -   cbn [ZApi.i_total_in ZApi.i_total_out ZApi.i_init zinst]. unfold zi_init. cbn [iz_z]. exact iz0_totals.
  -   intros n Hn. cbn [ZApi.z_bound zinst]. unfold ZApi.ZH_MAX, ZHarness.ZB_MAX in *.
    rewrite (cbound_eq n ltac:(change (2 ^ 20) with 1048576; lia)).
    unfold cbound. rewrite !Z.shiftr_div_pow2 by lia.
    change (2 ^ 12) with 4096; change (2 ^ 14) with 16384; change (2 ^ 25) with 33554432. unfold ZApi.ZH_MAX.
    Z.to_euclidean_division_equations. lia.
  -   cbn [ZApi.z_dstate ZApi.z_dwin ZApi.z_dprev ZApi.z_dhead ZApi.z_dpend ZApi.z_isize ZApi.z_wsize zinst].
    unfold ZApi.ZH_MAX. repeat constructor; lia.
  -   exact zinst_deflate.
  -   intros size c Hs Hl Hb. cbn [ZApi.z_bound zinst] in *. pz.
    unfold ZApi.ZH_MAX in Hs.
    assert (Hcb : 0 <= compressBound_m size <= 2 * 2 ^ 20 + 13).
    { rewrite (cbound_eq size ltac:(change (2 ^ 20) with 1048576; lia)).
      pose proof (cbound_range size ltac:(change (2 ^ 20) with 1048576; lia)). change (2 ^ 20) with 1048576 in *. lia. }
    destruct iz0_totals as [TI0 TO0].
    apply iloop_ok.
    + exact Hb.
    + symmetry. exact Hl.
    + lia.
    + lia.
    + cbn [ZApi.i_init zinst]. unfold zi_init, IINV. cbn [iz_s iz_z]. split; [exact INV_is0|]. rewrite TI0, TO0. lia.
    + cbn [ZApi.i_init zinst]. unfold zi_init. cbn [iz_z]. rewrite TI0. lia.
    + cbn [ZApi.i_init zinst]. unfold zi_init. cbn [iz_z]. rewrite TO0. lia.
    + cbn [ZApi.i_init zinst]. unfold zi_init. cbn [iz_z]. rewrite TI0, TO0. unfold ZHarness.ZI_FUEL. lia.
  -   intros c x H. rewrite i_call_eq. cbv zeta. cbn [snd].
    cbn [ZApi.i_wants_window zinst] in H. unfold zi_wants_window in H. unfold wans in *.
    exact (inflate_p_refused 6%N g0 (iz_s x) (zi_zcall c x 1 1) Z_NO_FLUSH H).
  -   intros c x _. rewrite !i_call_eq. cbv zeta. cbn [fst snd]. unfold wans.
    exact (inflate_p_out_same (6%N, g0) (iz_s x) (zi_zcall c x 1 1) Z_NO_FLUSH).
  -   intros c x ok. rewrite i_call_eq. cbv zeta. cbn [snd]. apply inflate_p_rc_range.
Qed.
