(*         TRIAL            (ZI_INFLATE_P converter route): J6S/InflArmLib6 carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require SymExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac AllocSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvDec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Export IS6hp.   (* P2-B: the iset_head store lemmas (       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require Export InflInvC.   (* P2-B: pinvc (image-free) *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflArmLib6p () := KReplay.lz_vm "#$d,I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t-s5icall!s~wregs00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!vAX4D17b3J6P9InflCtx6p4LMEM00K!w6r2iw01!uX25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!wG>Z01C!txr6ir_putC!vlh5cv_NO!sri6ic_retC8!ssT5Hoare6ret_ok!sfV8PropExec4getr!v8mR0K!}5D1!|JG1!y9@!}5-!z6-4True01C!tP@4BvWf!ugjic_sp!{N<3add!t7i9IMG6P_TOP!svkNF_FRAME!svi;INF_SCRATCH!ybm!vy>2lt!w==pow!#4E72eq!#4D=6modulo!y0mZP!v%m!srk4ic_S!sqjcv!sqk5ic_I0!vLm!sroNI!uZmP!tfn!srlic_WB!tfm!srpN!}~9or0!utj8ic_flush!sujcv!suo7ic_TOT!ubj7cv!stn8ic_hooks!x]mfa!srn!#=yi6cv_opq!ssi9ic_nofastI!#@M<!wfj6ic_o_Z!ssjoffimg!thoS!ssoI!ssoP!ssoW!~hmd_fZC9!stT2E16SymAux3se!#F'=sub!tzpS!stpI!stpP!stp!xRpZ!vVpZ!vVpZO!stp!vVpS!u`pS!y8pS!u`pI!tjpI!tjpP!stnsp47!sti9ic_Sbelow!svi6lm_ro!#U2dRod6p;rod6p_clea!#Y~jlm_scC;!srY2DP2Zi4IS6P;is6_scalarsK!#9pT3J6S8ISLayout7is_ptrs!#`lt9iset_head!t$s3w_!#F]mh!#[Si7lm_lens!#>JYMemRel5cell!uS\2DP5DPImg5psegsK!#i]:3nat!#`:3!sE2!x~g6ZIface7arr_get!xvs7is!w8%!x-lwork!ttw!s~Z!tt68lm_codes!tus8is!t#\!#729winC!#nF7not!#3tu_wind!#9Bj5lm_in!w'uc_in!#oZX!#5iBc!x#mo!toxr!xbuc_outbuf!xbmz!#9Pjizs6p!tfmf!#?ki8iframe!tik7!yD%c!#;;_4cell!y3s6ir!{-Z!#6t9map_f!u^`6mapped!taqZ!suqS!suqP!suq!#L5_!y5$ArmLib6p?icset_msg_fact!#<=s:ic_next!#9;u9!u1+!t$s;ic_avail!u+v;!v/'!#9Su<!u-+!t'i!#F6%3arr!u}wtota!w%w<!t&+!w&v8ic_adler!u+wdata_type!t's6ic!|7$!$0XT7CatExec6wbyte!#O<Y:SymEx2Expr2zwC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!tO%!#6Gg:msg6p_addrK!swh!$9{$1!tldRod6p8ROD6P_LO!$2I@;bv_unsigned!tGpHI!#Kv78eq_ind_rK!$>6B2!#>^_=!z%%_insideC4!#m%%9micromega9SatDivModCZ_mod_nonneg!s,&!#mZ;>pow_pos!sNC:pow!sJ&K!$0w:1!$A2;:comparison!$1E=7!sL%e!vi<4list01I!ut5:ZM!s1';!s|%!w#$!$BK-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!#]I<!v>%!uvG3!t\I3!t\E3!x;<8B!t<&!sH6!{+-CZ!sT$Checker_sou!xp?bool!$LQ-!sF81!t@A=!t@0!sR6!{`&4find!uxE7!$<d<of_natC!#6/;length!~dB2K!uD@!~d02!xFD5Psatz06!sOK!tLO!z87!#3L+3!sD@!ztG6!sJF7!$-<75False00!#:8_Bfields_write_other!#o-e:is6_layout!stf8is6_vals!srkSIZE!srfA!u\,_within!wQ`Acell!wP0!}^E5!$,5<mul!}{=eq_dec!ym26Specif7sum!#4A$!$-{_9!uE%nil!#7>H1!#@$73and01!vv`@cell!{G0!st_?!st-sameC<!#E}\!#W^/3FXG6Stores>!#`Y&!xuK4!tTw;!tT,k!#F|`!#^\$_!#G'$".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Unset Lia Cache. Unset Nia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section ArmFor.
  Variables (iv : ivariant) (flush : Z).
  Definition arm_for (m : Z) : AM unit :=
    if m =? HEAD then arm_HEAD iv
    else if m =? FLAGS then arm_FLAGS
    else if m =? TIME then arm_TIME
    else if m =? OS then arm_OS
    else if m =? EXLEN then arm_EXLEN
    else if m =? EXTRA then arm_EXTRA
    else if m =? NAME then arm_NAME
    else if m =? COMMENT then arm_COMMENT
    else if m =? HCRC then arm_HCRC
    else if m =? DICTID then arm_DICTID iv flush
    else if m =? DICT then arm_DICT iv flush
    else if m =? TYPE then arm_TYPE iv flush
    else if m =? TYPEDO then arm_TYPEDO iv flush
    else if m =? STORED then arm_STORED iv flush
    else if m =? COPY_ then arm_COPY_
    else if m =? COPY then arm_COPY
    else if m =? TABLE then arm_TABLE iv flush
    else if m =? LENLENS then arm_LENLENS iv flush
    else if m =? CODELENS then arm_CODELENS iv flush
    else if m =? LEN_ then arm_LEN_ iv
    else if m =? LEN then arm_LEN iv
    else if m =? LENEXT then arm_LENEXT iv
    else if m =? DIST then arm_DIST iv
    else if m =? DISTEXT then arm_DISTEXT iv
    else if m =? MATCH then arm_MATCH iv
    else if m =? LIT then arm_LIT
    else if m =? CHECK then arm_CHECK
    else if m =? LENGTH then arm_LENGTH
    else if m =? DONE then arm_DONE
    else if m =? BAD then arm_BAD
    else if m =? MEM then arm_MEM
    else arm_SYNC.

  Lemma dispatch_eq : forall w, dispatch iv flush w = arm_for (is_mode (w_s w)) w.
  Proof. intros w. unfold dispatch, arm_for, abind, gs. reflexivity. Qed.
End ArmFor.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma gr_eq : forall {A} (f : iregs -> A) s c r, gr f (mkW s c r) = ARun (f r) (mkW s c r).
Proof. reflexivity. Qed.
Lemma gs_eq : forall {A} (f : inflate_state -> A) s c r, gs f (mkW s c r) = ARun (f s) (mkW s c r).
Proof. reflexivity. Qed.
Lemma us_eq : forall f s c r, us f (mkW s c r) = ARun tt (mkW (f s) c r).
Proof. reflexivity. Qed.
Lemma uc_eq : forall f s c r, uc f (mkW s c r) = ARun tt (mkW s (f c) r).
Proof. reflexivity. Qed.
Lemma ur_eq : forall f s c r, ur f (mkW s c r) = ARun tt (mkW s c (f r)).
Proof. reflexivity. Qed.
Lemma aret_eq : forall {A} (a : A) w, aret a w = ARun a w.
Proof. reflexivity. Qed.
Lemma aleave_eq : forall {A} w, @aleave A w = ALeave w.
Proof. reflexivity. Qed.
Lemma BITS_eq : forall n s c r, BITS n (mkW s c r) = ARun (BITSv (ir_hold r) n) (mkW s c r).
Proof. reflexivity. Qed.
Lemma HOLD_eq : forall s c r, HOLD (mkW s c r) = ARun (ir_hold r) (mkW s c r).
Proof. reflexivity. Qed.
Lemma DROPBITS_eq : forall n s c r,
  DROPBITS n (mkW s c r) = ARun tt (mkW s c (irset_bits (irset_hold r (Z.shiftr (ir_hold r) n)) (wrap32 (ir_bits r - n)))).
Proof. reflexivity. Qed.
Lemma INITBITS_eq : forall s c r, INITBITS (mkW s c r) = ARun tt (mkW s c (irset_bits (irset_hold r 0) 0)).
Proof. reflexivity. Qed.
Lemma BYTEBITS_eq : forall s c r,
  BYTEBITS (mkW s c r) = ARun tt (mkW s c (irset_bits (irset_hold r (Z.shiftr (ir_hold r) (Z.land (ir_bits r) 7))) (wrap32 (ir_bits r - Z.land (ir_bits r) 7)))).
Proof. reflexivity. Qed.
Lemma set_mode_eq : forall m s c r, set_mode m (mkW s c r) = ARun tt (mkW (iset_mode s m) c r).
Proof. reflexivity. Qed.
Lemma go_bad_eq : forall m s c r, go_bad m (mkW s c r) = ARun tt (mkW (iset_mode s BAD) (icset_msg c m) r).
Proof. reflexivity. Qed.
Lemma set_adler_check_eq : forall v s c r, set_adler_check v (mkW s c r) = ARun tt (mkW (iset_check s v) (icset_adler c v) r).
Proof. reflexivity. Qed.

(* [comment removed for export] *)
End FXG.
Ltac mstep1 lem := rewrite abind_run; rewrite lem; cbv beta iota.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* [comment removed for export] *)
End FXG.
Ltac irnorm := cbv beta iota delta [irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret
                                   w_s w_c w_r wset_s wset_c wset_r];
               cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition pullr (c : icall) (r : iregs) : iregs :=
  mkIR (ir_next r + 1) (wrap32 (ir_have r - 1)) (ir_put r) (ir_left r)
       (wrap64 (ir_hold r + shl64 (arr_get (ic_input c) (ir_next r)) (ir_bits r))) (wrap32 (ir_bits r + 8))
       (ir_in r) (ir_out r) (ir_ret r).

Lemma PULLBYTE_eq : forall s c r,
  PULLBYTE (mkW s c r) = if ir_have r =? 0 then ALeave (mkW s c r) else ARun tt (mkW s c (pullr c r)).
Proof. intros. reflexivity. Qed.

Lemma NEEDBITS_k_S : forall k n s c r,
  NEEDBITS_k (S k) n (mkW s c r)
  = if ir_bits r <? n then
      (if ir_have r =? 0 then ALeave (mkW s c r) else NEEDBITS_k k n (mkW s c (pullr c r)))
    else ARun tt (mkW s c r).
Proof.
  intros. cbn [NEEDBITS_k]. unfold abind, gr. cbn [w_r]. destruct (ir_bits r <? n); [|reflexivity].
  rewrite PULLBYTE_eq. destruct (ir_have r =? 0); reflexivity.
Qed.
Lemma NEEDBITS_k_done : forall k n s c r, n <= ir_bits r -> NEEDBITS_k k n (mkW s c r) = ARun tt (mkW s c r).
Proof.
  intros k n s c r H. destruct k; [reflexivity|]. rewrite NEEDBITS_k_S.
  replace (ir_bits r <? n) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

(* [comment removed for export] *)
Lemma pull_hold_lt : forall ho b bi, 0 <= ho < 2 ^ bi -> 0 <= bi -> 0 <= b < 256 -> 0 <= ho + b * 2 ^ bi < 2 ^ (bi + 8).
Proof.
  intros ho b bi Hho Hbi Hb. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
  pose proof (Z.pow_pos_nonneg 2 bi ltac:(lia) Hbi). nia.
Qed.

(* [comment removed for export] *)
Lemma pullr_small : forall c nx hv pt lf ho bi i o rt,
  0 < hv < 2 ^ 32 -> 0 <= bi <= 56 -> 0 <= ho < 2 ^ bi -> 0 <= arr_get (ic_input c) nx < 256 ->
  pullr c (mkIR nx hv pt lf ho bi i o rt)
  = mkIR (nx + 1) (hv - 1) pt lf (ho + arr_get (ic_input c) nx * 2 ^ bi) (bi + 8) i o rt.
Proof.
  intros c nx hv pt lf ho bi i o rt Hhv Hbi Hho Hb. unfold pullr. cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
  f_equal.
  - apply wrap32_id. lia.
  - pose proof (pull_hold_lt ho (arr_get (ic_input c) nx) bi Hho ltac:(lia) Hb) as HL.
    assert (2 ^ (bi + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia).
    pose proof (Z.pow_pos_nonneg 2 bi ltac:(lia) ltac:(lia)).
    assert (0 <= arr_get (ic_input c) nx * 2 ^ bi) by nia.
    unfold shl64. rewrite Z.shiftl_mul_pow2 by lia.
    rewrite (wrap64_id (arr_get _ _ * _)) by lia. apply wrap64_id. lia.
  - apply wrap32_id. lia.
Qed.


Lemma pullr_small' : forall c r,
  0 < ir_have r < 2 ^ 32 -> 0 <= ir_bits r <= 56 -> 0 <= ir_hold r < 2 ^ ir_bits r -> 0 <= arr_get (ic_input c) (ir_next r) < 256 ->
  pullr c r
  = mkIR (ir_next r + 1) (ir_have r - 1) (ir_put r) (ir_left r) (ir_hold r + arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r)
         (ir_bits r + 8) (ir_in r) (ir_out r) (ir_ret r).
Proof. intros c r. destruct r. cbn. intros. apply pullr_small; assumption. Qed.

Lemma BITSv_land : forall h n, 0 <= h -> 0 <= n <= 32 -> BITSv h n = Z.land h (Z.ones n).
Proof. intros h n Hh Hn. rewrite Z.land_ones by lia. apply BITSv_mod; lia. Qed.

(* [comment removed for export] *)
Lemma land_ones_mod : forall h n, 0 <= n -> Z.land h (Z.ones n) = h mod 2 ^ n.
Proof. intros. apply Z.land_ones. lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma icset_outbuf_facts : forall c a,
  ic_next_in (icset_outbuf c a) = ic_next_in c /\ ic_avail_in (icset_outbuf c a) = ic_avail_in c
  /\ ic_next_out (icset_outbuf c a) = ic_next_out c /\ ic_avail_out (icset_outbuf c a) = ic_avail_out c
  /\ ic_input (icset_outbuf c a) = ic_input c /\ ic_outbuf (icset_outbuf c a) = a
  /\ ic_total_in (icset_outbuf c a) = ic_total_in c /\ ic_total_out (icset_outbuf c a) = ic_total_out c
  /\ ic_adler (icset_outbuf c a) = ic_adler c /\ ic_data_type (icset_outbuf c a) = ic_data_type c
  /\ ic_msg (icset_outbuf c a) = ic_msg c.
Proof. intros c a. destruct c. repeat split; reflexivity. Qed.

Lemma icset_msg_facts : forall c m,
  ic_next_in (icset_msg c m) = ic_next_in c /\ ic_avail_in (icset_msg c m) = ic_avail_in c
  /\ ic_next_out (icset_msg c m) = ic_next_out c /\ ic_avail_out (icset_msg c m) = ic_avail_out c
  /\ ic_input (icset_msg c m) = ic_input c /\ ic_outbuf (icset_msg c m) = ic_outbuf c
  /\ ic_total_in (icset_msg c m) = ic_total_in c /\ ic_total_out (icset_msg c m) = ic_total_out c
  /\ ic_adler (icset_msg c m) = ic_adler c /\ ic_data_type (icset_msg c m) = ic_data_type c
  /\ ic_msg (icset_msg c m) = m.
Proof. intros c m. destruct c. repeat split; reflexivity. Qed.

Lemma wrap8_range : forall x, 0 <= wrap8 x < 256.
Proof. intros x. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
Lemma le1_wrap8 : forall x, Z_to_le_bytes 1 x = Z_to_le_bytes 1 (wrap8 x).
Proof.
  intros x. unfold wrap8. cbn. f_equal. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256. rewrite Z.mod_mod by lia. reflexivity.
Qed.
Lemma wrap8_mod : forall x, wrap8 x = x mod 256.
Proof. intros x. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma wrap32_pred : forall x, 0 < x < 2 ^ 32 -> wrap32 (x - 1) = x - 1.
Proof. intros x Hx. apply wrap32_id. lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
End FXG.
Ltac open_ictx C :=
  pose proof (ic_ret _ C) as Cret; pose proof (ic_sp _ C) as Csp; pose proof (ic_ZP _ C) as CZP; pose proof (ic_S _ C) as CS;
  pose proof (ic_I0 _ C) as CI0; pose proof (ic_P0 _ C) as CP0; pose proof (ic_WB _ C) as CWB; pose proof (ic_flush _ C) as Cflush;
  pose proof (ic_TOT0 _ C) as CTOT0; pose proof (ic_hooks _ C) as Chooks; pose proof (ic_nofast _ C) as Cnofast;
  pose proof (ic_o_Z _ C) as CoZ; pose proof (ic_o_S _ C) as CoS; pose proof (ic_o_I _ C) as CoI; pose proof (ic_o_P _ C) as CoP; pose proof (ic_o_W _ C) as CoW;
  pose proof (ic_d_fZ _ C) as CfZ; pose proof (ic_d_fS _ C) as CfS; pose proof (ic_d_fI _ C) as CfI; pose proof (ic_d_fP _ C) as CfP; pose proof (ic_d_fW _ C) as CfW;
  pose proof (ic_d_ZS _ C) as CZS; pose proof (ic_d_ZI _ C) as CZI; pose proof (ic_d_ZO _ C) as CZO; pose proof (ic_d_ZW _ C) as CZW;
  pose proof (ic_d_SI _ C) as CSI; pose proof (ic_d_SP _ C) as CSP; pose proof (ic_d_SW _ C) as CSW;
  pose proof (ic_d_IP _ C) as CIP; pose proof (ic_d_IW _ C) as CIW; pose proof (ic_d_PW _ C) as CPW;
  pose proof (ic_sp47 _ C) as Csp47; pose proof (ic_Sbelow _ C) as CSb;
  unfold INF_FRAME, INF_SCRATCH, IMG6P_TOP in Csp, CfZ, CfS, CfI, CfP, CfW, CSb.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac open_lmem HM :=
  pose proof (lm_rod _ _ _ HM) as Mrod; pose proof (lm_sc _ _ _ HM) as Msc; pose proof (lm_lens _ _ _ HM) as Mlens;
  pose proof (lm_work _ _ _ HM) as Mwork; pose proof (lm_codes _ _ _ HM) as Mcodes; pose proof (lm_win _ _ _ HM) as Mwin;
  pose proof (lm_in _ _ _ HM) as Minp; pose proof (lm_out _ _ _ HM) as Mout; pose proof (lm_zs _ _ _ HM) as Mzs;
  pose proof (lm_fr _ _ _ HM) as Mfr; pose proof (lm_outc _ _ _ HM) as Moutc;
  pose proof (lm_map_f _ _ _ HM) as Mmap_f; pose proof (lm_map_Z _ _ _ HM) as Mmap_Z; pose proof (lm_map_S _ _ _ HM) as Mmap_S;
  pose proof (lm_map_P _ _ _ HM) as Mmap_P; pose proof (lm_map_W _ _ _ HM) as Mmap_W;
  cbn [w_s w_c w_r] in Mrod, Msc, Mlens, Mwork, Mcodes, Mwin, Minp, Mout, Mzs, Mfr, Moutc, Mmap_f, Mmap_Z, Mmap_S, Mmap_P, Mmap_W;
  unfold INF_FRAME, INF_SCRATCH in Mfr, Moutc, Mmap_f.   (* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac open_retc HRC := pose proof HRC as Mret; unfold RETC, INF_FRAME in Mret; cbn [w_r] in Mret.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac open_frame Mfr :=
  let X := fresh in pose proof Mfr as X; unfold iframe6p, INF_FRAME in X;
  destruct X as (Fsv & F104 & F96 & F88 & F72 & F56 & F48 & F40 & F32 & F24 & F16 & F8 & Fd0);
  rewrite ?Z.add_0_r in Fd0.   (* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac open_zs Mzs :=
  let X := fresh in pose proof Mzs as X; unfold izs6p in X;
  destruct X as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac open_lx HX :=
  let X := fresh in pose proof HX as X; unfold LX in X; cbn [w_s w_c w_r] in X;
  destruct X as (Xwrap & Xwbits & Xlive & Xflags & Xin & Xret & Xmsg & Xhd & Xbk & Xfg);
  (* E12 (      ): the FLAGS clause, hidden from lia like the wrap clause *)
  let Tg := type of Xfg in change (@id Prop Tg) in Xfg;
  (* [comment removed for export] *)
  repeat match goal with
         | Xw0 : ((?w = 5 \/ ?w = 1) \/ (?w = 0 /\ ?b)) \/ (?w = 2 \/ ?w = 3 \/ ?w = 6 \/ ?w = 7) |- _ =>
             (* E10 (      ): LX's wrap clause has the raw disjunct; E12: and the gzip / auto-detect one *)
             let Rg := fresh "Xwrap_rng" in
             assert (Rg : 0 <= w <= 7) by (clear - Xw0; destruct Xw0 as [[[Xw1 | Xw1] | [Xw1 _]] | [Xw1 | [Xw1 | [Xw1 | Xw1]]]]; rewrite Xw1; clear; lia);
             change (@id Prop (((w = 5 \/ w = 1) \/ (w = 0 /\ b)) \/ (w = 2 \/ w = 3 \/ w = 6 \/ w = 7))) in Xw0
         end;
  (* E12 (      ): the flags clause has 4 disjuncts (with nested ones); hidden from lia like the wrap clause *)
  let Tf := type of Xflags in change (@id Prop Tf) in Xflags;
  (* E9z window (      ): LX's wbits clause names the mode now; hidden from lia like the wrap clause, with its range *)
  let Tw := type of Xwbits in
  lazymatch Tw with ((_ \/ 8 <= ?w <= 23) /\ _) =>
    let Rw := fresh "Xwbits_rng" in
    assert (Rw : 0 <= w <= 23) by (clear - Xwbits; destruct Xwbits as ([(E & _) | E] & _); lia) end;
  change (@id Prop Tw) in Xwbits.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac bk_side :=
  first [ assumption
        | cbn [is_mode is_back iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits
               iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra
               iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens
               iset_work iset_codes iset_sane iset_back iset_was iset_self_blk iset_reqwrap iset_reqbits];
          unfold bk_ok in *;
          cbv [FLAGS HCRC SYNC HEAD TIME OS EXLEN EXTRA NAME COMMENT DICTID DICT TYPE TYPEDO STORED COPY_ COPY TABLE LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM] in *;
          first [ assumption | lia ] ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac open_fix HF :=
  let X := fresh in pose proof HF as X; unfold LFIX, INF_FRAME in X;
  destruct X as (G2 & G25 & G10 & G11 & G21 & G31 & G29 & G24 & G19 & G3 & G4).
Ltac open_vars HV :=
  let X := fresh in pose proof HV as X; unfold LVARS in X; cbn [w_r] in X;
  destruct X as (G9 & G18 & G1 & G22 & G23 & G26).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac open_pinv HP :=
  let X := fresh in pose proof HP as X; unfold pinvc in X;
  destruct X as ((PNI & PNO) & PL & PS & PX & PB & PC & _);
  cbn [w_s w_c w_r] in PS, PX, PB, PC;
  let Y := fresh in pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as Y;
  destruct Y as (SR & CI & RI & WI & CR).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac open_rinv RI :=
  let X := fresh in pose proof RI as X; unfold RINV in X;
  destruct X as (Rnx0 & Rhv0 & Rnh & Rpt0 & Rlf0 & Rpl & Rin & Rout & Routp & Rbits & Rhold);
  lazymatch type of Rhold with 0 <= ?ho < 2 ^ ?bi =>
    assert (Rhold64 : 0 <= ho < 2 ^ 64)
      by (clear - Rhold Rbits; pose proof (Z.pow_lt_mono_r 2 bi 64 ltac:(lia) ltac:(lia)); lia)
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac open_cinv CI :=
  let X := fresh in pose proof CI as X; unfold CINV in X;
  destruct X as (Cil & Col & Cni0 & Cai0 & Cnai & Cno0 & Cao0 & Cnao & Cinb & Coutb & Cti & Cto & Cad & Cdt).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition arm_stops : list Z :=
  [pc6p_ret; pc6p_leave; pc6p_mem; pc6p_need_dict;
   AddrP.f_inflate_table; AddrP.f_inflate_fast; AddrP.f_adler32; AddrP.f_memcpy; AddrP.f_updatewindow;
   (addr! (AddrP.f_inflate + 0x20c)); (addr! (AddrP.f_inflate + 0x1690)); (addr! (AddrP.f_inflate + 0x67c)); (addr! (AddrP.f_inflate + 0x7c8)); (addr! (AddrP.f_inflate + 0x1050))] ++ arm6p_pcs.   (* [comment removed for export] *)
(* [comment removed for export] *)
Definition arm_rets : list expr := map ELit arm6p_pcs.
Definition ilS : cfg := CFG [] [] arm_rets arm_stops [].
(* [comment removed for export] *)
Definition ilSx (extra : list Z) (av : list aview) : cfg := CFG [(0%nat, 256); (1%nat, 65536); (2%nat, 2 ^ 32)] [] arm_rets (extra ++ arm_stops) av.

(* [comment removed for export] *)
Definition arm_pins_core : list (Z * expr) :=
  [(2, EVar 32%nat); (8, EVar 33%nat); (10, EVar 34%nat); (11, EVar 35%nat); (22, EAdd (EVar 33%nat) (ELit 168));
   (31, ELit (-16180)); (29, ELit 30); (25, ELit AddrP.a_inflate_1); (20, ELit 16209);
   (18, EVar 36%nat); (19, EAdd (EVar 37%nat) (EVar 38%nat)); (1, EVar 39%nat); (23, EVar 40%nat); (24, EVar 41%nat)].
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition arm_pins : list (Z * expr) := arm_pins_core ++ [(27, EAdd (EVar 43%nat) (EVar 44%nat))].
Definition j11_pins : list (Z * expr) := arm_pins_core ++ [(26, EAdd (EVar 43%nat) (EVar 44%nat))].
Definition j1011_pins : list (Z * expr) := arm_pins_core ++ [(27, EAdd (EVar 43%nat) (EVar 44%nat)); (26, EAdd (EVar 43%nat) (EVar 44%nat))].
Definition arm_vb : list (nat * Z) :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 7); (36%nat, 2 ^ 31); (37%nat, 2 ^ 63); (38%nat, 2 ^ 31);
   (39%nat, 2 ^ 31); (40%nat, 2 ^ 64); (41%nat, 64); (42%nat, 2 ^ 31); (43%nat, 2 ^ 63); (44%nat, 2 ^ 31)].
Definition arm_pvals (v : icv) (r : iregs) : list Z :=
  [cv_sp v - 224; cv_S v; cv_ZP v; cv_flush v; ir_have r; cv_P0 v; ir_put r; ir_left r; ir_hold r; ir_bits r; ir_out r;
   cv_I0 v; ir_next r].
(* [comment removed for export] *)
Definition arm_var0 : nat := 45.

(* [comment removed for export] *)
End FXG.
Ltac arm_symexP P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  let pins := eval vm_compute in (P ++ xpins) in
  let vb := eval vm_compute in (arm_vb ++ xvb) in
  let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in
  symex DPImg.psegs C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms.
Ltac arm_symex C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  arm_symexP arm_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* [comment removed for export] *)
End FXG.
Ltac j11_symex C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  arm_symexP j11_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms.
Ltac j1011_symex C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  arm_symexP j1011_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition bmod (f : Z -> Z) (i : Z) : Z := f i mod 256.
Definition hmod (f : Z -> Z) (i : Z) : Z := f i mod 65536.
Definition wmod (f : Z -> Z) (i : Z) : Z := f i mod 4294967296.
Lemma bmod_range : forall f i, 0 <= bmod f i < 256.
Proof. intros. unfold bmod. apply Z.mod_pos_bound. lia. Qed.
Lemma hmod_range : forall f i, 0 <= hmod f i < 65536.
Proof. intros. unfold hmod. apply Z.mod_pos_bound. lia. Qed.
Lemma wmod_range : forall f i, 0 <= wmod f i < 4294967296.
Proof. intros. unfold wmod. apply Z.mod_pos_bound. lia. Qed.
Lemma bmod_get : forall f i, 0 <= f i < 256 -> bmod f i = f i.
Proof. intros. unfold bmod. apply Z.mod_small. lia. Qed.
Lemma hmod_get : forall f i, 0 <= f i < 65536 -> hmod f i = f i.
Proof. intros. unfold hmod. apply Z.mod_small. lia. Qed.
Lemma wmod_get : forall f i, 0 <= f i < 2 ^ 32 -> wmod f i = f i.
Proof. intros. unfold wmod. apply Z.mod_small. lia. Qed.
Lemma cells_bmod : forall M P n f, cells DPImg.psegs M P 1 1 n f -> (forall i, 0 <= i < n -> 0 <= f i < 256) -> cells DPImg.psegs M P 1 1 n (bmod f).
Proof. intros M P n f Hc Hr i Hi. rewrite bmod_get by (apply Hr; lia). exact (Hc i Hi). Qed.
Lemma cells_hmod : forall M P n f, cells DPImg.psegs M P 2 2 n f -> (forall i, 0 <= i < n -> 0 <= f i < 65536) -> cells DPImg.psegs M P 2 2 n (hmod f).
Proof. intros M P n f Hc Hr i Hi. rewrite hmod_get by (apply Hr; lia). exact (Hc i Hi). Qed.
Lemma cells_wmod : forall M P n f, cells DPImg.psegs M P 4 4 n f -> (forall i, 0 <= i < n -> 0 <= f i < 2 ^ 32) -> cells DPImg.psegs M P 4 4 n (wmod f).
Proof. intros M P n f Hc Hr i Hi. rewrite wmod_get by (apply Hr; lia). exact (Hc i Hi). Qed.
(* [comment removed for export] *)
Definition famA (c : icall) (s : inflate_state) (k : nat) : Z -> Z :=
  match k with
  | 0%nat => bmod (arr_get (ic_input c))
  | 1%nat => hmod (arr_get (is_lens s))
  | _ => wmod (arr_get (is_codes s))
  end.
(* [comment removed for export] *)
End FXG.
Ltac fam_side :=
  intros; cbn [famA];
  first [ apply bmod_range | apply hmod_range | apply wmod_range
        | lazymatch goal with |- 0 <= F0 _ _ < _ => unfold F0; lia end ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Lemma pins_of_regs : forall v s c r R,
  LFIX v R -> LVARS v (mkW s c r) R ->
  getr R 2 = zw (cv_sp v - 224) /\ getr R 8 = zw (cv_S v) /\ getr R 10 = zw (cv_ZP v) /\ getr R 11 = zw (cv_flush v)
  /\ getr R 22 = zw (cv_S v + 168) /\ getr R 31 = zw (-16180) /\ getr R 29 = zw 30 /\ getr R 25 = zw AddrP.a_inflate_1 /\ getr R 20 = zw 16209
  /\ getr R 18 = zw (ir_have r) /\ getr R 19 = zw (cv_P0 v + ir_put r) /\ getr R 1 = zw (ir_left r)
  /\ getr R 23 = zw (ir_hold r) /\ getr R 24 = zw (ir_bits r) /\ getr R 27 = zw (cv_I0 v + ir_next r).
Proof.
  intros v s c r R HF HV. unfold LFIX, LVARS, INF_FRAME, A6P_JTAB in *. cbn [w_r] in HV.
  destruct HF as (G2 & G25 & G10 & G11 & G21 & G31 & G29 & G24 & G19 & G3 & G4).
  destruct HV as (G9 & G18 & G1 & G22 & G23 & G26).
  repeat split; assumption.
Qed.

(* [comment removed for export] *)
End FXG.
Ltac arm_begin C HM HRC HX HF HV HP :=
  open_ictx C; open_lmem HM; open_retc HRC; open_lx HX; open_fix HF; open_vars HV; open_pinv HP;
  lazymatch goal with
  | RI : RINV _ _ _, CI : CINV _ _ _ |- _ =>
      open_rinv RI; open_cinv CI;
      pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P25 & P10 & P11 & P21 & P31 & P29 & P24 & P19 & P9 & P18 & P1 & P22 & P23 & P26);   (* [comment removed for export] *)
      unfold mapped in *
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma arm6p_pc_jt : forall m, HEAD <= m < SYNC -> arm6p_pc m = jt6p_entry (m - HEAD).
Proof. intros m Hm. reflexivity. Qed.

(* [comment removed for export] *)
Lemma jt6p_off_eq : forall k, jt6p_off k = jt6p_entry k - A6P_JTAB.
Proof. reflexivity. Qed.

(* [comment removed for export] *)
Definition JT (m : Z) : Z := jt6p_off (m - HEAD).

(* [comment removed for export] *)
Lemma jt6p_read_lit : forall mem (a : Z) k e,
  rod6p_clear mem -> 0 <= k < 31 -> a = A6P_JTAB + 4 * k -> e = jt6p_off k ->
  exists bs, rdn DPImg.psegs mem (zw a) 4 = Some bs /\ bytes_le_to_Z bs = e.
Proof. intros mem a k e HM Hk -> ->. exact (jt6p_read mem k HM Hk). Qed.

(* [comment removed for export] *)
End FXG.
Ltac jt_read_close Hrod :=
  lazymatch goal with
  | |- exists bs, rdn DPImg.psegs ?m (zw ?a) 4 = Some bs /\ bytes_le_to_Z bs = ?e =>
      let k := eval vm_compute in ((a - AddrP.a_inflate_1) / 4) in
      apply (jt6p_read_lit m a k e Hrod); [lia | reflexivity | vm_compute; reflexivity]
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma MFRAME_refl : forall v p M, MFRAME v p p M M.
Proof. intros v p M. split; [lia|]. split; [intros x Hx; exact Hx | intros; reflexivity]. Qed.

Lemma MFRAME_trans : forall v p0 p1 p2 M M' M'',
  MFRAME v p0 p1 M M' -> MFRAME v p1 p2 M' M'' -> MFRAME v p0 p2 M M''.
Proof.
  intros v p0 p1 p2 M M' M'' (A1 & A2 & A3) (B1 & B2 & B3). split; [lia|]. split; [intros x Hx; apply B2, A2, Hx|].
  intros x N1 N2 N3 N4. rewrite B3; [apply A3; try assumption; lia | assumption | assumption | assumption | lia].
Qed.

Lemma MFRAME_store : forall v p0 p1 p1' M M' (a : Z) bs,
  MFRAME v p0 p1 M M' -> p1 <= p1' -> 0 <= a -> a + Z.of_nat (length bs) <= 2 ^ 64 ->
  (  (cv_sp v - INF_FRAME - INF_SCRATCH <= a /\ a + Z.of_nat (length bs) <= cv_sp v)
  \/ (cv_S v <= a /\ a + Z.of_nat (length bs) <= cv_S v + 7176)
  \/ (cv_ZP v <= a /\ a + Z.of_nat (length bs) <= cv_ZP v + 112)
  \/ (cv_P0 v + p0 <= a /\ a + Z.of_nat (length bs) <= cv_P0 v + p1')) ->
  MFRAME v p0 p1' M (wbytes M' (zw a) bs).
Proof.
  intros v p0 p1 p1' M M' a bs (Hp & Hg & HE) Hp1 Ha0 Ha1 Hz.
  split; [lia|]. split; [intros x Hx; apply wbytes_grows; exact (Hg x Hx)|].
  intros x N1 N2 N3 N4. rewrite wbytes_inside; [| exact Ha0 | exact Ha1 |].
  - apply HE; [exact N1 | exact N2 | exact N3 | lia].
  - pose proof (u64_range x). lia.
Qed.

Lemma MFRAME_mono : forall v p0 p1 p1' M M', MFRAME v p0 p1 M M' -> p1 <= p1' -> MFRAME v p0 p1' M M'.
Proof.
  intros v p0 p1 p1' M M' (Hp & Hg & HE) H. split; [lia|]. split; [exact Hg|].
  intros x N1 N2 N3 N4. apply HE; try assumption. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Stores.
  Variable v : icv.
  Hypothesis C : ictx v.

  (* [comment removed for export] *)
  Lemma izs6p_outbuf : forall M c a, izs6p v M c -> izs6p v M (icset_outbuf c a).
  Proof. intros M c a H. destruct c. exact H. Qed.

  (* [comment removed for export] *)
  Lemma izs6p_other : forall M c (b : Z) bs,
    izs6p v M c -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
    (cv_ZP v + 112 <= b \/ b + Z.of_nat (length bs) <= cv_ZP v) ->
    izs6p v (wbytes M (zw b) bs) c.
  Proof.
    intros M c b bs H Hb0 Hb1 Hd. pose proof (ic_ZP _ C) as CZP. unfold izs6p in *.
    destruct H as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
    repeat match goal with |- _ /\ _ => split end;
      (eapply cell_write_other; [eassumption | lia | cbn; lia | lia | lia | cbn; lia]).
  Qed.

  (* [comment removed for export] *)
  Definition iframe6p_ok (a k : Z) : Prop :=
    a + k <= cv_sp v - INF_FRAME \/ cv_sp v <= a \/
    (cv_sp v - INF_FRAME + 64 <= a /\ a + k <= cv_sp v - INF_FRAME + 72) \/
    (cv_sp v - INF_FRAME + 80 <= a /\ a + k <= cv_sp v - INF_FRAME + 88) \/
    (cv_sp v - INF_FRAME + 112 <= a /\ a + k <= cv_sp v - INF_FRAME + 120).

  Lemma iframe6p_other : forall M (b : Z) bs,
    iframe6p v M -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 -> iframe6p_ok b (Z.of_nat (length bs)) ->
    iframe6p v (wbytes M (zw b) bs).
  Proof.
    intros M b bs H Hb0 Hb1 Hok. pose proof (ic_sp _ C) as Csp. unfold iframe6p, iframe6p_ok, INF_FRAME, INF_SCRATCH, IMG6P_TOP in *.
    destruct H as (Fsv & F104 & F96 & F88 & F72 & F56 & F48 & F40 & F32 & F24 & F16 & F8 & Fd0).
    split.
    { intros rg o Hro. pose proof (Fsv rg o Hro) as X. cbn in Hro.
      assert (Ho : 120 <= o /\ o + 8 <= 224)
        by (clear -Hro; destruct Hro as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]]]]]; injection E as <- <-; lia). clear Hro.
      apply (cell_write_other _ _ _ _ _ _ _ X); [lia | cbn; lia | lia | lia | cbn; lia]. }
    repeat match goal with |- _ /\ _ => split end;
      (eapply cell_write_other; [eassumption | lia | cbn; lia | lia | lia | cbn; lia]).
  Qed.

  (* [comment removed for export] *)
  Lemma LMEM_store_scalar : forall s c r s' M off bs,
    LMEM v (mkW s c r) M ->
    0 <= off -> (off + Z.of_nat (length bs) <= 168 \/ 7160 <= off /\ off + Z.of_nat (length bs) <= 7176) -> 0 <= ir_put r <= cv_NO v ->
    is6_scalars (wbytes M (zw (cv_S v + off)) bs) (cv_S v) (ISP (cv_ZP v) (cv_WB v)) (iset_head s' (cv_hd v)) ->
    is_lens s' = is_lens s -> is_work s' = is_work s -> is_codes s' = is_codes s -> is_window s' = is_window s ->
    LMEM v (mkW s' c r) (wbytes M (zw (cv_S v + off)) bs).
  Proof.
    intros s c r s' M off bs HM Ho0 Ho1 Hput Hsc' E1 E2 E3 E4.
    open_ictx C. open_lmem HM.
    constructor; cbn [w_s w_c w_r]; rewrite ?E1, ?E2, ?E3, ?E4.
    - intros x Hx. rewrite wbytes_inside; [exact (Mrod x Hx) | lia | lia |]. unfold offimg, IMG6P_TOP in CoS. unfold ROD6P_LO, ROD6P_HI in Hx. clear - Hx CoS Ho0 Ho1 CS. lia.
    - exact Hsc'.
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mlens); cbn; lia.
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mwork); cbn; lia.
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mcodes); cbn; lia.
    - intros Hwn. apply (cells_write_other _ _ _ _ _ _ _ _ _ (Mwin Hwn)); [cbn; lia | lia | lia | lia | lia |]. unfold sep in CSW. lia.
    - destruct (Z.eq_dec (cv_NI v) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Minp); [cbn; lia | lia | lia | lia | lia |]. specialize (CSI ltac:(lia)). unfold sep in CSI. lia.
    - destruct (Z.eq_dec (ir_put r) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mout); [cbn; lia | lia | lia | lia | lia |]. specialize (CSP ltac:(lia)). unfold sep in CSP. lia.
    - apply izs6p_other; [exact Mzs | lia | lia | unfold sep in CZS; lia].
    - apply iframe6p_other; [exact Mfr | lia | lia | unfold iframe6p_ok, INF_FRAME; unfold sep in CfS; lia].
    - (* [comment removed for export] *) pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6P_TOP in Csp_o, Moutc |- *; apply (cell_write_other _ _ _ _ _ _ _ Moutc); [lia | cbn; lia | lia | lia | unfold sep in CfS; lia].
    - apply mapped_wbytes. exact Mmap_f.
    - apply mapped_wbytes. exact Mmap_Z.
    - apply mapped_wbytes. exact Mmap_S.
    - apply mapped_wbytes. exact Mmap_P.
    - intros Hwn. apply mapped_wbytes. exact (Mmap_W Hwn).
  Qed.

  (* [comment removed for export] *)
  Lemma LMEM_store_out : forall s c r r' M val b,
    LMEM v (mkW s c r) M ->
    0 <= ir_put r < cv_NO v -> arr_len (ic_outbuf c) = cv_NO v ->
    ir_put r' = ir_put r + 1 -> Z_to_le_bytes 1 val = Z_to_le_bytes 1 b ->
    ir_out r' = ir_out r ->     (* [comment removed for export] *)
    LMEM v (mkW s (icset_outbuf c (arr_set (ic_outbuf c) (ir_put r) b)) r') (wbytes M (zw (cv_P0 v + ir_put r)) (Z_to_le_bytes 1 val)).
  Proof.
    intros s c r r' M val b HM Hput Hlen Hput' Hvb Hout'.
    open_ictx C. open_lmem HM.
    pose proof (icset_outbuf_facts c (arr_set (ic_outbuf c) (ir_put r) b)) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & _).
    assert (HNO : 0 < cv_NO v) by lia.
    specialize (CoP HNO). specialize (CfP HNO). specialize (CSP HNO). specialize (CPW HNO).
    constructor; cbn [w_s w_c w_r]; rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?F6, ?F7, ?Hput', ?Hvb.
    - intros x Hx. rewrite wbytes_inside; [exact (Mrod x Hx) | lia | cbn; lia |]. unfold offimg, IMG6P_TOP in CoP. unfold ROD6P_LO, ROD6P_HI in Hx. clear - Hx CoP Hput CP0. cbn. lia.
    - unfold is6_scalars in *. apply (fields_write_other DPImg.psegs _ _ is6_layout _ is6_SIZE _ _ Msc is6_layout_within); [lia | unfold is6_SIZE; lia | lia | cbn; lia |].
      unfold sep in CSP. unfold is6_SIZE. clear - CSP Hput CP0 CS. cbn. lia.
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mlens); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CSP; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mwork); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CSP; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mcodes); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CSP; cbn; lia].
    - intros Hwn. apply (cells_write_other _ _ _ _ _ _ _ _ _ (Mwin Hwn)); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CPW. cbn. lia.
    - destruct (Z.eq_dec (cv_NI v) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Minp); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CIP. cbn. lia.
    - apply cells_snoc; [| lia |].
      + intros i Hi. rewrite arr_get_set_other by lia.
        apply (cell_write_other _ _ _ _ _ _ _ (Mout i Hi)); [lia | cbn; lia | lia | cbn; lia | cbn; lia].
      + rewrite arr_get_set_same by lia. rewrite Z.mul_1_l. apply cell_write_same; [lia | cbn; lia].
    - apply izs6p_outbuf. apply izs6p_other; [exact Mzs | lia | cbn; lia | unfold sep in CZO; cbn; lia].
    - apply iframe6p_other; [exact Mfr | lia | cbn; lia | unfold iframe6p_ok, INF_FRAME; unfold sep in CfP; cbn; lia].
    - (* [comment removed for export] *) rewrite Hout'. pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6P_TOP in Csp_o, Moutc |- *; apply (cell_write_other _ _ _ _ _ _ _ Moutc); [lia | cbn; lia | lia | cbn; lia | unfold sep in CfP; cbn; lia].
    - apply mapped_wbytes. exact Mmap_f.
    - apply mapped_wbytes. exact Mmap_Z.
    - apply mapped_wbytes. exact Mmap_S.
    - apply mapped_wbytes. exact Mmap_P.
    - intros Hwn. apply mapped_wbytes. exact (Mmap_W Hwn).
  Qed.

  (* [comment removed for export] *)
  Lemma LMEM_store_msg : forall s c r M m,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    LMEM v (mkW s (icset_msg c m) r) (wbytes M (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 (msg6p_addr m))).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflArmLib6p ()) [] "#0HHp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001Pg002hg004@S10g004cS11g005AS12Q!s%1g005fS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g006KQ10Q11Q15!sY%;O1S1<pB1!tL%6mS1=g007KS1>p,1vg008XS1?f4f3f2O3f1O3g009mS1@g00:HS1Ag00:dS1Bg00;BS1Cf3O1O2Q1AQ!s2%g00<YS1Dp,1vO1O2O2g00=ep,1vp,1C!s5$?2g00@2g00A3!sN%g00B?Q!up$BbS1E!ug$!u_&FO1S1Gg00CGS1H!s=$g00Ceg00DAQ1GQ!s;&O2dO3O2!sD$Dd!t?,S1IQ1@Q!u1$F0S1JQ1Jg00FMg00G]S1K!tb$HmS1L!s0$J?S1M!u5'Q!up$KKS1NQ!s<'g00KgS1O!tG$!tv,P!s6$E!s%1!sB&QO1S1RO1S1SO1S1TO1S1UO2S1V!tA$LDS1WQ!wS$L^S1X!t9+!sy$!xN$YO2S1ZQ1BO3S1[O2S1\O2S1]g00M>!uc,!u`$NQ!wf$NJS1^!u?'S1_!sB'JQ!s='!u8'!s%+QO1!u#%`O1S1aO1S1bO2Q1VO2Q!tp$Q1X!sd1!z@$cO2S1d!tk&eO2S1f!uN$OV!th9PaS1g!th,h!th-g!th7E!s/'!t`$i!ts%!ty'jO2S1k!tr3!sn+!vW$l!tj&mO2S1n!tj$Ql!tj9S8S1o!tj,p!tj-o!xn+TDS1q!y:,V!si&A!u,$!}P$rQ!sG/N!s4+Q1OQ!yA&!xy$sO2S1tO2O2S1uO2S1v!tl$UP!tl9V\S1w!tl,x!tl-!s=&Q!}2,!tg0B!s?0N!s4+Q!tL'yO2S1z!tL$Wh!tL2A!tL%Y4S1{!tL,|!tL-{!v:+Z@S1}!tQ0g00[LS1~!sU$!wh%!sG&!w]%20!s='{!s=-!tI&!ur&Q!sz/A!sg-!vm+!}#%FO1S21O1S22O1S23O2S24O2!vd-!t4+!yF0!tH+YO2S25!tP&!v8$26O2S27!u>%f!v89]5S28!to/!s4'!{/'!~j+29!#5m'^D!ss9_RS2:!wr/!s4'!ud-8O1S2;O2S2<!st&``!st2!sw,aoS2=!sw0!s4&Q!sd%!sU2c;S2>!sU0>!sU5!sR&dGS2?!sR0?!sR0!tk&eTp!#8P-fdS2@g00g@!s=0hMS2A!#3f,b!s<$iZ!uO-2A!~:-j!sF$jg!uo/!xQ%!}2+S2B!sZ$!}r&!s@-!#;N'l4!sf5!|9+S2C!sf$!|l5!sf+mA!tn2!yb+!zq+g00nN!ua0o\S2Dg010]S2EQ2E!#8A,KO2S2FQ1LO2S2G!|l$K!s4&H!v;04g011:!tK/DQ2GQ2H!vA04g012H!sL/B!sO-!v644!uN'13!#7d-2C!s[-!v'4!s[,4d!t^8!v144g0162!sR1!uR-!u847@!sR>!u;5g018N!sX>!u85g019\!sX>!u88:jp!vv3!u/-!v|@<8p!v|3!sa0!w&>=F!tv2!s^/!tv8>T!sX2!tg3!v0:?bp!uV4!sa5!tA5!ty+A0p!u\4!t83!sg@B!#@k/A!|5-!#8G,22!#6Y$IO2S2JO2g01CL!s^2kQ2G!s@$D!xT$Q1?fWfVfUO3fTfR!ud$EiS2KfTO1g01G;!sL'XfWfVO3S2LfUfS!sO$HGS2MfU!w?+g01IV!yE-!#;j+2Ng01J`S2Og01L:S2PQ2L!sW$MNS2Q!sN'!s|$NZ!tA'YfXfWO3S2RfVfT!sC$OhS2Sg01PkS2TfV!#AbBFO1S2UO1S2V!#A`'2WO2S2XQ1Pg01R2S2YQ2Yg01RQS2Z!sH%[!#D@32Q2U!sB%\O1S2]!sr'^g01S0S2_Q1=g01TBS2`Q2PQ2R!sH$2O7g01U!uH+ZfYfXO3S2afWfUO4Q2SQ2TfW!u>C!s+$29O1S2b!tG%c!#D&,2dO2S2eQ1PQ!u181EQ14!sT,f!s/'gQ!u-'VhS2h!u-$a!u--X@!u-'[fZfYO3S2ifXfV!u-+X!u-E!w?,!tD'jO2S2kQ1rQ!w@$Q2[O1S2lO1S2m!sj-E!s/0!#@Z$n!sr3o!u8+YOS2p!u8$i!u8-Zh!u8'\f[fZO3fYfW!y_$\5S2qQ20O1S2r!uE&Z!}9-!#Mc$!tn$Z!}I-!t>+\NS2sQ2PQ1?f]f\f[O3S2t!tI'!}n+]!tO%2tfZfX!vV+Z!#3E,!t73q!t72_4S2ug01`MS2vQ!t1,g01aa!uT'^f]f\O3S2wf[fY!t6+[!#3l,!t63Cg01bnS2xQ2wO1!t?-dBS2yQ2v!s>&!t:&e!#35'_f^f]O3S2zf\fZ!vk$fhS2!vX$f\!s_$zO1O3g01h4!s['`f_f^O3f]f[!sX$i@S2|!sX$]O2g01jO!sP'af`f_O3S2}f^f\!sS$k]S2~Q2Tf^Q1JQ2FQ1HQ2]O1S30O2S31!y_'!s%%mO1S32!y8&33g01l_S34Q2xQ2}!s=$5g01n6!t?'bfaf`O3f_f]!t<$oES35f_!#=I$O3g020I!sR'cfbfaO3f`f^O4Q35f`!#?p/3g021X!sS'dfcfbO3faf_!sS%a!#=e/3g022g!sS'efdfcO3fbf`!sS%!#=463g024!u/+ffefdO3fcfaO4Q2rQ35fd!#9<53!zL'25Efffc!#F8%!#Sp$26^S36g0289S37!sE%S38O1Q36ffO1O3!sS/9SS39Q!sE%9!sE5:oS3:!sE&:!sE5<KS3;!sE&;!sE/g02=hS3<Q2u!sE%2u!sd03<Q2y!s@&y!s~5?6S3=!s~&=!sE5@RS3>!sE&>!sE5AoS3?!sE&?!sE5CHS3@!sE&@!sE'!sB&DeS3A!sB$fc!#M>&!s$1!sp+Q36Q37fgfdO2S3B!v~%g!t;0Q39Q!s@%9!s@4:!s@&:!s@4;!s@&;!s@0!vj&B!vj%g!vj5!s@$y!st4=!st&=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!s=%A!s=$fd!vQ7Q!#_j$Q1?fiQ37fhfeO2fg!{a$F<S3Cffg02G>!#Z^82bO1S3DO1S3EO1S3FO2S3GO1S3Hg02HBS3IQ33g02I?S3JfeO1O2O3O3f0!wl0iffO2!wi%i!wi57fjfgO2S3K!wr%j!wr5!s@$:!s@4;!s@&;!s@0!wr&K!wr%j!wr5!s@$y!st4=!st&=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!wr+KO1fg!wr9!v51kfhO2S3L!v5%k!v55!s@$:!s@4;!s@&;!s@0!v5&L!v5%k!v55!s@$y!st4=!st&=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!v5+LO1fh!v55!{#-mQ37flfiO2fkO3Q3CfjQ3HQ!zB$Q3J!yr$!z=2!vf$mfj!z=%9fm!vc57fnfkO2S3M!vl%n!vl5!s@$;!s@0!vl&M!vl%n!vl5!s@$y!st4=!st&=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!vl+MO1fk!vl7!uq1oflO2S3N!uq%o!uq5!s@$;!s@0!uq&N!uq%o!uq5!s@$y!st4=!st&=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!uq+NO1fl!uq3!y]-qQ37fpfmO2fo!y]%n!y]0m!y]5!vJ$qfn!y]%:fq!vG57frfoO2S3O!vP%r!vP5O!vP%r!vP5!s@$y!s@0!vP&!st$=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!vP+OO1fo!vP5!uU1sfpO2S3P!uU%s!uU5P!uU%s!uU5!s@$y!s@0!uU&!st$=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!uU+PO1fp!uU1!x}-uQ37ftfqO2fs!x}%r!x}0q!x}5!v-$ufr!x}%;fu!v'57fvfsO2S3Q!v4%v!v45!s@$y!s@0!v4&Q!v4%v!v45!s@$>!s@4?!s@&?!s@4@!s@&@!s@'!v4+QO1fs!v43!u91wftO2S3R!u9%w!u95!s@$y!s@0!u9&R!u9%w!u95!s@$>!s@4?!s@&?!s@4@!s@&@!s@'!u9+RO1ft!u9/!xE-yQ37fxfuO2fw!xE%v!xE0u!xE1!uj+yfv!xE$2ufy!ug57fzfwO2S3S!up%z!up5S!up%z!up5!s@$>!s@4?!s@&?!s@4@!s@&@!s@'!up+SO1fw!up1!tu1{fxO2S3T!tu%{!tu5T!tu%{!tu5!s@$>!s@4?!s@&?!s@4@!s@&@!s@'!tu+TO1fx!tu,!we-}Q37f|fyO2f{!we%z!we0y!we5!uN$}fz!we%yf}!uK57f~f{O2S3U!uT%~!uT5!s@$>!s@4?!s@&?!s@4@!s@&@!s@'!uT+UO1f{!uT/!tY0p+01@f|O2S3V!t\$!s7$!t_5!sC$>!sC7?!sC&?!sC7@!sC&@!sC-!th+VO1f|!th'!w<,p+01B!ti&Af}O2!sb%!wE$~!wE0}!#5K4!uJ'Bf~!#5N$!uG$B!uG5!sL$C!t%%2S3W!uV+C!uV5W!uV+C!uV5W!uV+C!uV2WO1!u1&!wA4!tO'D!u[$O2S3X!tO+D!tO5X!tO+D!tO5X!tO+D!tO2X!tO%A!tO%!w$1F!tP&E!v>%!w'$D!w'$!uA$!w-/!sH%!w14!u:'F!ur%2!u7+F!u75!sO$G!t2%2S3Y!uF+G!uF5Y!uF+G!uF2Y!uF%D!uF'!t04H!uH$O2S3Z!t0+H!t05Z!t0+H!t02Z!t0%EO3!vN3J!t1&I!uX%!vN$H!vN+G!vN3F!vN5!ts'!sF$G!vN%!t%%!tp5!sO$K!t2%2S3[!u#+K!u#2[!u#%HO3!v/0!si'L!u%$O2S3\!si+L!si2\!si%IO3!uh1N!sj&M!tr%!uh$L!uh+K!uh3J!uh5!tT'N!u0%2!tQ+N!tQ2!sL$O!t/%2!t]%LO3g02JP!t_-Q!sO&P!td$O2S3]!s^$O3S3^!te&N!te3MO1O2S3_O3S3`Q1:!vC$Ag02K]g02LlS3aQ19f0O2S3bO2Q1NQ3bg02MVO2O2g02NeS3cQ1<!tH$f1O1Q1<!u1$<f0g02OCS3dQ1;O1O3i201opB0120fjf1f0O2!te&P!te3O!te%ef1O4g02Oe!sL&GQ3ef1g02Q0S3f!$1A13g!$-L&!s=&O2!s7'!sE$h!s4'l!#}8&!s+%S3ig02QaS3jQ1PQ1UO2S3k!#~,&PO2S3l!sa'UO!#~F'V!sl'S3m!s/'n!sN'!s\$oQ2@g02RIS3p!t$%f1O3pB0000i212Ha!v+$1S3qQ!sS$!sd'VO2S3r!tr+!sI$sQ!tm%2!zn$tQ!tb+2I!tb+2J!tb,u!s/'v!t&&!tR%2I!tR,!tL'w!tL02JO2S3x!tL1yQ3f!#\J,cO2S3z!t}'^!w53c!s1,d!w23{!u>';O2S3|!u>-;!u>,<!u>,}!s/'~!u>1;!u>440!u>1<O2S41!u>042!tL&1sO2S43!tL,1s!xH,t!tL+4!#yd%S45!tL01s!tL56!x21tO2S47!tL18!vd$M!zs/49!sW'!$>W+!zh,Z!v\24:!}k$!tW$of3f0f1O2i221!y`%2S4;Q3oQ!tF$!s5$<f4g02RmS4=g02SGg02Sm!z`'O2Q3leS4>O1S4?Q44!|t%!t'%8!t'%!s~'@!s~$1!s~'Af9Q!s^%BQ3}p+01S!s^&>!s^1CQ3oQ!yd$!s5$Df?!s^&EQ3up+01V!s^&C!s^1F!s^$r!s^'GfD!s^&HQ3mp-0!#h;$TNS4Ig02TnS4JO1g02UZS4KQ!s3&V:S4LQ1=f1O2S4Mg02VXS4NQ1=!sE$W6S4Og02WZS4P!s;'XES4Qg02XdS4RQ4Rg02YDS4Sg02YdS4TQ!sQ&Q4QQ!sG$Q!sB$ZHS4U!sB;lS4V!u#%[WS4WQ1=Q1BO2S4Xg02\:S4Yg02\aS4Z!sA$3O2S4[O4g02]DS4\O7S4]g02]dS4^!t27f3O6S4_O7S4`Q3dQ4RO1Q!t]9Q!tX$Q!tH$^HS4ag02^oS4b!s<$[Q!tl%3FO2S4cO3S4dO4Q4\O7O8g02_R!sz,SO2S4eg02`4f0f2Q!yx$`fS4fg02aFS4gO2Q1WQ!s6%ff0f2O2Q4gO3dg02bR!u|%f1O3O4S4hi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!yF$6i274__p!s4%7S4i!y8%Q1!$=/%f0O2!xs%j!|i'Jf1!u]&k!|s-126!s+$7S4lf0Q1!#5K+p+01bO3i287__arith!tW$8i297__sat57!s7$9i2:!s7&6!s7$:i2;2z!sT%;i2<!sC&5!s7$<i2=!s7&4!s7$=!sN'>!s=&2!s7$>i2?!s7&1!s7$?!sN'@!s=&0!s7$@i2A!s7%49!s7$A!sN'B!s=&8!s7$B!sC-@!sw->i2C!sw&3!s7$C!td-<!s+$:!s+$9i2D!sO&!sx%DQ3gQ3iQ3kQ3nQ3qQ3sQ3tQ3vQ3wQ3yQ3zQ3{Q3|Q3~Q40Q42Q43Q45Q46Q48Q49Q!#52,4;Q4<Q!#4A04@Q4AQ!#3u04CQ4DQ!#3Q04FQ4GQ!#3,&!xv&4I!~q$Q!~y&Q4MQ!~e&Q4O!|59!~G8Q4_!s@<!|}@!|m11bO2S4mO3S4nQ!~[$c1S4o!sJ$!sG%PO2S4pQ11Q1TO1O3S4q!}>&Q!~a:4O6S4rO7O7S4s!~cJ!td%d!tC'cO2S4tO3S4uQ4aQ!t_&pQ19O3S4v!~g+Q4eQ4!{7%!y;%!zy%5!}B%!}:%i2E4__p!#7v$ES4w!wS,1@f1!}P'Jf0!v+&xQ1VO2f2O2O2S4y!}]$JQ4k!te&z!#>S,!}^/!s+$ES4{f0Q1eQ1_!}g2!ti%!za%9!z~-;!{8-=!s8->!s+$?!s8-!|,%A!s8-!|K<!s+$!|@<!s+$D!uO&3Gg02cTS4|g02d4S4}Q1;Q3eO2O1O2S4~!uf$e!|]1zQ3{!vc'=g02dTS50Q4Jg02e4S51g02e`S52!sD%fIS53Q1=Q32O2S54Q!s?$Q!s:%2lO2S55!s4'ZO2S56O3O3g02g2S57O2Q!t&$Q51!s_1mO2!s7'!se+!$/g$O2S58O3O3Q!se$!}'&!s7$!#=&+g^S59!yo$LQ1=f!ti$:f1g02h<S5;!zj$O4S5<!}X[!{X@!{O%!$7t4!s%28!$5k0!s$'S5=O2S5>!|+$!#=B$!$ZC%2S5?!}W+!tP?5?Q4Y!tV7!$:3'E!$7N,!#}W$c!t\9!t`%@O2!}O'7!~U,O!#?q9hZS5A!vVVnQ4aQ5>!uYH!w'K!un429!u_=!ug,BO2S5C!wI$[!upK!yC<]Q4r!sd,g02i>S5D!z-md!vV$!y1Pu!uK+O6O8O8!#6nBi2F4__x!#6h$F!#6|$!#3''!#T~$Q5=f!$SJ$f1Q!yH$2Q1~!#48$f!$Rk$S5EQ5=!#Nv$5Bf1!#\1'NQ1Bf2O2f4O!$TL'Jf3!#Ar$5F!s=%Nf4Q1JQ5F!#7T$5G!#Ut%ibS5H!#L0-!s+2!#7m&F!#7s$!#BP$!#Vq$5O2!#7q'f4p!#_r&NO!#B4$8i2G6__sat!#A/$Gi2H!s6%!#AV$Hi2I!s6%!#Aw$IQ2q!u5&3G!t1&!}m$!#SD%5IQ4~O2O2O1eO7O6i2J2Hx!vl$Ji2K1!s1%KQ2KQ3`O1S5JeQ5Jeg02j?Q2T!ti$!$I',2kOg02l]Q2Op+01QQ!$H_+S5KQ2!sR,O3g02miS5L!tg$_fgg02o5!#B+hK!#B+5N!#B+5Q!#B+5T!#B+4Q!#B%X!#KZK!~30S5M!#?QHS5N!tj'!#IT%!xH%O!#IL55Pf0Q1n!wD+p+01_O3S5Q!yl%!#=@,!#>f~!#>fF!xo~!xo\!#Gu~!#Gu]jO2O3S5RQ4YQ!#GO,!#G4$5S!z=I5R!z=$!#FeP!#F]$!#FZ=jO2S5T!#FZ-5U!#6w+!sD$V!#FY?f0Q1mQ1h!zq24S5W!t]$!#FY~!#FYX!#el'5LO2S5X!#FH&!{6~!{6XQ4iQ!#U<6`O!x]%!vx~!vxSS5Y!v^~!v^\wQ!#N69`!#N6~!#N6aQ4|Q!#N+%_O2O1S5ZO2S5[!ze%S5\!w07!v|$!#B0$!#5S2!#KpD!#H@Wb!#DA&mO3S5]!#;a/!#4wF!#EK'O7S5^!#5Y'!tZW!#5p%!t`+cO3S5_!#J&H!s[%_Q4tO3S5`!#I,1!#6cGF!w?&!#F0$5Ef0!#E}%T!#E}$S5a!sB'VQ1Jf2!#Er%b!#nD%JQ5b!#En%c!sX%!#EV4f0!#oD,!#4n%fy!~g0G!s+$H!s+$Ii2L!#E4$!sH%L!#Gu&kQ3G!tl&[!#t6,S5dO2e!tt'X!sK%!s:$O?Q2MQ3`!#64+2NQ5KO4e!s>62OQ2PQ3^O1S5e!#E%,O4eg030JS5f!#Eb'2X!$cB%2^!$\u$Q2`!~8$!#my$GQ3_ff!#3[~!#3[Z!|m3!#Ui$!|r,!z,@p!yw$p!zZ+!ys9!wq$PQ1PO2f0!xQ-!#4W~!#4WO4|Q2[O1!tp$eS5g!#J+~!#J+~!#J+d!#Cp02W!#Cp$h!#C'P!#J<0!#BZ$2WO2S5i!#BW6Q!#J+~!#J+~!#J+~!#J+n!#HaJ!#94%hg031YS5j!~A'!xz%^!$/w$S5k!#I/e!#Hd&Q5ig032<S5lQ1P!t3$S5mO2S5n!#Hu?Q!#H]~!#H]Y5YQ!#@\8!yP5!$&q$3O2S5o!$&q,3!$&q+4!$#q15p!$&n03!$%H35!$-T0!sh0!sF$rQ3f!%5515sQ1|!$%7+25!tD3t!{LAQ!#C&[!#AYa!zB$!#AKI!#A=$!#4s+!#A=P!#@|+nQ!#@r&5cQ5i!#@hLp!$=}$S5u!t4$8!z&ei2M!#x\%!s7%Mi2N!s7%6!#<O$Ni2O!s7&!#`/$O!#b`'Q2XQ5mO2!#Aq-2XO2O2eO@!$vt$Q3`!#@_7Q5!$h=$7eQ!#A1-!$}M&!$||&Q2h!#A12eQ!#<D~!#<D~!#<Dud!#<D$v!#<DedO2S5w!#<D~!#<D~!#<D~!#<D~!#<DVvQ!#<?2g!#<?&x!#<?owQ!#<:%gO2S5yO2S5z!#<:~!#<:~!#<:E5oQ5pQ5qQ5rQ5sQ!#:P~!#:P_x!#:PTv!#:Pbz!#:P/w!#:P8Q!#:5l!s+$M!s+$N!s+$!#9l-eQ5y!#9l1e!#9l4!#9B5!#9l9!%6>$mQ!%5X&Q2p!#9l2d!#Sw~!#Sw~!#Sw;!#kG$rO2S5{!y:${!#T&Fr!sY$!#T&~!#T&`mO1S5|!ts$e!#>d~!#>d~!#>ds!#pt%}!#>dejO2S5~!#>d~!#>d~!#>d~!#>d~!#>dV}!#>d%5{!xu'o!#>d%60!#>do~Q5lQ1r!t-$S61O2S62!#>d~!#>d~!#>d~!#>d~!#>d4!xS%!#>dP}!#>da62!#>d/~!#>d~!#>dDkQ61!#>d1k!#>d4!#>:5!#>d,2r!#>g+O!%L?JQ2sp+01R!#>}'!$cf,NO!|/$3fdf0O1!#4OhL!#4O5O!#4O5R!#4O5U!#?;v!%v:&S64Q4aQ64!#?@F!vq&!sc+!#?J6S6!$SC$!#?M~!#?MG!$Fu%!t}-S66e!#3Fv!$1/r5MQ4_!$Am,!$6jJ!$/M'!#>M$!$YN&Q!$6k6f0Q27!|<+p+01T!#w7/!~Rs!w=y!uh'!#7cV!$52:r!$5L`5?O3S67!$5D1!$Um85O6!$GF0!t0IjQ1=Q64!t9$O3S68!#>j/S69!#8iH!#>s-S6!vm11@f2!$6%,f!|L$;!$6$$!$z`%!$5}%5l!|o'!$6A%6<!#?@8F!#?F-S6=f0Q26Q1|!%wz,!zL0!#3M$!zL~!zLB!#7z~!#7z5!$5E8a!$5E~!$5EY6>!v^~!v^\!$5E;a!$5E~!$5Ek63!$\K%6?!$5B%6@!#Fj}!#6069Q1=Q5:f1!$[D%3O2S6AO4!$6@|!$ZE%E!#=6'BQ4mO3Q!$K0/6C!#GlA7Q4aQ6B!#G?'!#Hb`8!#TL+6B!$6M$6D!#HpG!s[&DQ4t!u:2O7S6E!#7;Hi2P4__x3!s4$PS6!$6^'=!$Uk+2Q1bO2!$6h&6;!#6w$!#IW&<Q5F!#Gu%G!$6P:!s+$PS6G!#to/!#7-6B!|L0!#J${!#I,'!#9E+!&%},!#JA,6?!%ve,O2eO@i2Q3Hwn!vO$QQ!%oB&!%-;%OQ3HQ63O3S6H!#J:M!%oN$!#4'$!%1/$Qp+01NO2S6Ip+01PO3O1!#KH$!v|%eQ3c!%Ez$!sE%1!s3$!tX$6H!%odJf0O2S6JO!#='$2g032YS6K!%|a,BO2g0339S6L!%3J%!sB/3S6MQ2qQ6MO1S6NO2Q6LQ6MQ6N!v30!%1H$eO3S6O!tiK!uO&R!uj%f0Q6MQ3c!tO$B!sE$!t--R!%2P2Q!s\$3S6P!t=<f0!t60T!t6%i2R1z!v'$Rg033YS6Q!t5,Q!t53P!#3K$RO3S6S!uO=!t6/S!sY%TO6!uf+f0O6i2S2E!$&I$Sf0O1Q6N!#Ps+Q!vRF6TQ3GQ6Rf!#chiN!#;r5Q!#;r5T!#;r5WQ2@Q!#NT~!#NTG66eS6U!v+~!v+O!#>x-5NQ!$\g$v!xF+p!#BX~!#BX\!v[~!v[[6:Q6=f0Q1uQ1p!#4:,!vg0!#I@-!vg~!vg~!vg~!vg&!#Iv9c!#Iv~!#IvZV!v^~!v^\!#Iv;c!#Iv~!#IvlR!#Iv&W!#Iv&X!#Ivw6FQ!#C}1!}k7F!#C}~!#C},!#<7&!#C}-!&H8'!#C}-W!sR+!#C}%!#=3+i2T1si2U1ei2V1nn200112T01021112U1112Vi2W2s!#c5$WQ2uQ3]O1fEO6!#h5+!#A?LQ2v!$U>$6Y!#@5$!#D''yp!#D'6!&3Y<!sU'!#Cz+Q6K!s>&O!#Cv%Q!#Cq+!s>/3S6ZQ2qQ6ZO1!sK5P!sK+[!sK$[O1!t_'O!t_CQ!ua,!uF$!#Cz+!t0/Q!t0+\!#D756P!t4<!#Cp+!t+$!#Cp%!#Ck$Q!#Cf$6S!tr=!sb/!#CD%]O6!tc&R!#CE$!#C?,2qQ6\O1!#CD/!uuARO1Q6]!#CE%dQ!#@B~!#@Bdz!uD+p!$j;~!$j;\!v[~!v[Z!#cn$!s%/Q!#Si+!s%'!%5t2!%6^'8Q!%6H$!%5\1!#Y<2!s+-!#YC$6O2S6^f4!#qc&O4f2!sA&5O2S6_O4f1Q!#YeF!#hl:!#h188O6!#iF`6BO3!#iCG9O6S6`!%1f^!$/\BY!#[w&5!%5m'!t[;:O6O7S6a!tY~!tY$29!tYD;O6S6b!v4zb!s+,5C!#x&,iO1S6cO2S6dO3!%7[23EO1S6eO1O1S6fO2S6gO3S6hQ4!%;@'4O2S6i!uPB<O6S6j!uP]!s|9=O6!$%@A?!#a#:69!%6R$!%6VD!#oh,Pi2X4__x4!s4$Xi2Y4__x!sN%Yi2Z4__x!sV%Z!s+$!#p@%i2[4__p!#`7$[i2\4__p!sj%\i2]4__p!sj%]i2^4__p!sj%^!#4,G1@f6!#q5-2O!&j0$f7O!%7a/6O2S6kf9!s:%6kf;O!%7n+Q1JQ5BQ6cO2Q!xU%lf6O2f=!sJ$f?Q1Af5f6!#r+,5!#r+-!s?%!#r%/!s+;!#b61!s+$X!s+$Y!s+$Z!#rY-!s+$[!s+$\!s+$]!s+$^f0!#zU$!#<u%jO1O2Q1\Q1fQ1nQ1yQ1x!%g:,!#F<'!%_W'!&[\'!se'!#;a0p+01bp+01cp+01dp+01fO!#:s$!#;u~!#;uR6VQ!#Iox!z0C=!%J0833!%J0+!%J,$[O2Q!%J$7!#;J=6^f4!#;4%7O2O4f2!#;N,!sW'6_f3!s=,!#n6ED!#6/T5?g034`Q4X!#3D&6!#4lB!#m\9!#nUB!#</+i!#l|$!#4_6!#:4q!#7e&2b!#:4+6`!t>E!#;n~!um+Q!#;Kz!#:W/F!up-j!w0~!%InNaQ!#<9'!#:K-E!#:K+!#:OP!#:G$!#:?$!#:7$i2_4__x!#:9$_!#:E-!#:=$!#:5$!~aE1WQ1=f!#O?$Q!%IS&!#t#+3!#t#$1!$+,+f4!$+?+!$3=&8O2!#:0&!#:D$8O2!#:7&6k!#9u%Q1AQ6lf9O2f?!sc/7!t&$f7f9O!%L7/7!#:9-8!sB%Jf9!%+|$6m!t`'Q6mQ1c!#;o&!#:WC!#:cT_!#:i:f0!#:K+!$5p,!#:Q,!#:H4^!#:Q/a!#:Q,f?p!%M'&Vp+01Yp+01Zp+01[p+01]O!#9\$!#Z=~!'+J-!#Z=-!#S'&!#Z>3!sS&!#Z>3!#Z/8!t:$WQ2y!#Z%$A!#Z%/!#TP<Q2x!#Yr%n!#Uc,Q!#Z$/1=!&4j%PO1!{<$@Q2~!#Z'&!&XT-BO2S6oQ33!#\z/36Q6I!su$5S6p!sd=cO2S6qQ2mQ39!sX%5S6r!sV=YO2S6sQ33f0O5!sM=HQ3DO1S6tO2S6u!tk'!v0'3:!tk-v!sl?17O1S6wO2S6x!ts$;!ts+y!s^?2\O1S6zO2S6{Q33Q3>!s^&!s[03G!#vv$Q3A!sE%!t#$|!t_@`O1S6}O2S6~!uM$!%6@&5S70!s_<2;O2S71Q33!',T'O5S72!u9@fO1S73O2S74!s_$>!s_,!w@=30O2S76!sW$?!sW,7!t8?6eO1S78O2S79!v/$?!vK'!u|<!%a,$!&qP%S7:O2S7;!wg$@!wg'7!'/%'O2O2S7=!s5/!|g$R!{N'>!{N1!zn%!zD2!z3$!{y&Q!t/%>!sM$!yV$!x|2!xc$!z`$!tE??!tE=!t&C!u&&!tW&?!sM$!yN$!xs%!xH%!wm%!wB2!w%$!ti%!v?0!tu=@!tuO!tZU!u~&!uA&!sD/;Q2mf0O5!tuGp+01M!tpN!}:4f0!}U'!u,;!tj4!v9&!u0$!td,S7A!tu8!tC'p+01NQ!#606!w-&O2!#3,,!sT&!#5x%!sH'!sF4!z[-!sF8!#5Y5!t<>!#5A%!st<!z@-!sF7!#5,,!sI'!sk6!#4m1!sE2!#4[2!sE3!#4A1!sE3!#4/1!sE3!z6-P!#3o+!sC&!xI-P!xI1!s$/Q!z#[!t4$!tC$!y?3f`!tV,P!y8<R!wz6Q!y80S!ui4Q!y80!sF8!y8:S!t<9!y8-!st8!y8-!sF7!y82S!y86Q!y8AQ!y8AQ!y8AQ!y8AQ!y80S!y81Q!y80S!y8A!s\+R!wh0T!tA4R!wh0!sF8!wh:T!wh6R!wh0!st8!wh-!sF7!wh2T!wh6R!whAR!whAR!whAR!whAR!wh0T!wh1R!wh0T!wh;!sw+!$:i%S!$:i2!|x%3S7B!}C8!$?{%U!sQ%2S7C!wP2Q7B!xd+Q!sD$!sB2!x`-U!sD5!#F56!t29!#Eq&!t27!xV-!t25!#4B-R!sb5!xM;Q7B!xK=!sC$!xI;!sC$!xG;!sC$!xE-U!xE,!sA$!xC-U!xC;O2O2f0!xz,T!}-0V!y_4U!wL0W!sF7!}-:W!}-6U!}-0!st8!wV-!sF7!}-2W!}-6U!}-AU!}-AU!}-AU!}-AU!wg0W!wg,!sC&!wi-WO!}-Cp+01V!wF0X!t?4V!wF<X!wF6V!wF0!st8!wF-!sF7!wF2X!wF6V!wFAV!wFAV!wFAV!wFAV!wF0X!wF1V!wF0X!wF9!su+!#5L%W!#5L2V!#5L&D!#5L>Y!sQ%2S7E!#4@3D!#5L,E!u90!sB$!x^-Y!sD5!#5L7!t28!#5L'!t26!xT-!t25!#5L-V!sb5!#5L<D!#5L>D!#5L>D!#5L>D!xC0Y!xC,!sA$!xA-YO!#5LIX!w+0Z!y]4Y!|d<[!|d6Y!|d0[!st7!w6-!sF7!|d2[!|d6Y!|dAY!|dAY!|dAY!|dAY!wG0[!wG,!sC&!wI-[O!|dAp+01Z!v|<\!v|6Z!v|0\!tk4Z!v|0!sF7!v|2\!v|6Z!v|AZ!v|AZ!v|AZ!v|AZ!v|0\!v|1Z!v|0\!v|7!ss+!#4`%[!#4`2Z!#4`&F!#4`>]!sQ%2S7G!#3T3F!#4`,G!u70!sB$!|Z-]!sD5!#4`7!t28!#4`'!t26!xR-!t25!#4`-Z!sb5!#4`<F!#4`>F!#4`>F!#4`>F!xA0]!xA,!sA$!x?-]O!#4`I\!|B<^!|B6]!|B0_!z14]!vn0!sF7!|B2_!|B6]!|BA]!|BA]!|BA]!|BA]!w#0_!w#,!sC&!w%-_O!|B?!v`$!vL0`!t;4^!vL0!sF7!vL2`!vL6^!vLA^!vLA^!vLA^!vLA^!vL0`!vL1^!vL0`!vL5!sq+!#3f%_!#3f2^!#3f&H!#3f>a!sQ%2S7I!~Z4H!#3f,!#lu17!#h%0a!sD5!#3f7!t28!#3f'!t26!xP-!t25!#3f-^!sb5!#3f<H!#3f>H!#3f>H!#3f>!#gA0a!x?,!sA$!x=-aO!#3fI`!{j0b!yY4a!v@0c!sF6!{j2c!{j6a!{jAa!{jAa!{jAa!{jAa!vQ0c!vQ,!sC&!vS-cO!{j=!v<$!v&0d!t94b!v&3d!v&6b!v&Ab!v&Ab!v&Ab!v&Ab!v&0d!v&1b!v&0d!v&3!zD,!~l%c!~l3b!~l'J!~l?e!sQ%2S7K!}`4J!~l-K!u30!sB$!~l-e!sD5!~l8!t28!~l+!t26!xN-!t25!~l/b!sb5!~l=J!~l?J!~l?J!~l?J!x=0e!x=,!sA$!x;-eO!~lJd!ux0f!yW4e!{H3g!{H6e!{HAe!{HAe!{HAe!{HAe!v10g!v1,!sC&!v3-gO!{H;!ur$!u`3h!u`6f!u`Af!u`Af!u`Af!u`Af!u`0h!u`1f!u`0h!u`1!yX,!~$%g!~$3f!~$'L!~$?i!sQ%2S7M!|t4L!~$-M!u10!sB$!~$-i!sD5!~$8!t28!~$+!t26!{--!t25!~$/f!sb5!~$=L!~$?L!~$?L!~$?L!x;0i!x;,!sA$!x9-iO!~$Jh!z~3j!z~6i!z~Ai!z~Ai!z~Ai!z~Ai!ui0kO!z~0i!uk0kO!z~9!uM$!u9Aj!u9Aj!u9Aj!u9Aj!u90l!u91j!u90l!u9/!xg,!}7%k!}73j!}7'N!}7?m!sQ%2S7O!|'4!$%Q+Q!sD$!sB2!}7-m!sD5!}78!t28!}7+!t26!}7-!t25!}7/j!sb5!}7=!$%8=!sC$!}7=!$%4=!sC$!x9-m!x9,!sA$!x7-mO!}7Jl!zWAm!zWAm!zWAm!zWAm!uD0oO!zW0m!uF0oO!zW7p+01n!tpAn!tpAn!tpAn!tp/20!tp1n!tp/!sC%!|G9o!|G3n!|G'P!|G>21!sQ%2S7Q!{;4P!|G-Q!y;2P!|G/21!sD5!|G8!t28!|G+!t26!|G,!t26!|G/n!sb5!|G=P!|G?P!|G?P!|G?P!x701!x7,!sA$!x5-1O!|GI20!z6@21!z6@21!z6@21!t}03!z6021!u#03!z66p+022!tOA2!tOA2!tO04!tO12!tO04!tO'!w5,!{]$23!{]222!{]'R!{]?5!sQ%2S7!$4'2Q7!$0U+Q7!$3_0!sB$!{]-5!sD5!{]8!t28!{]+!t26!{]-!t25!{]-!ud$!sb2!{]=!$0<=!sC$!{]=!$08=!sC$!x5-5!x5,!sA$!x3-5O!{]J4!ymA5!ymA5!t^07!ym15!t`07!ym4p+026!t-A6!t-08!t-16!t-0!sC$!zs57!zs36!zs'T!zs?9!sQ%2S7U!yg4!$-B+Q7!$1:2T!zs09!sD5!zs8!t28!zs+!t26!zs-!t25!zs/6!sb5!zs=T!zs?T!zs?T!zs?T!x309!x3,!sA$!x1-9O!zsJ8!yLA9!t?0;!yL19!tA0;!yL2p+02:!se0<!se1:!se0<!ua1!z1%;!z13:!z1'V!z1?!yH$:O2S7!$492Q7V!z1-!$3m0!sB$!z1-=!sD5!z18!t28!z1+!t26!z1-!t25!z1/:!sb5!z1=!$0l=!sC$!z1=!$0h=!sC$!x1-=!z1/!$0d/!sA%!z1G<!sx0>!y'1=!sz0?O1O5g035GS7X!y00>!y03=O1O2S7YO3S7Z!y3?!t{&2S7[!sY%\!uf0Z!y6-[O1S7]O5S7^!sH1!y<-@O1O5S7_!sG1!y?8!t>&`O5S7a!sV1!yE+!tA$bO5S7c!sH1!yK-!tA&d!sG0!yN/!wQ$S7e!sh1!yQ2S7f!sF0!yT3S7g!sF1!yW2S7h!sF1!yZ2S7i!sF1!xc-!u8&j!sD-!xd-!sD&kO2S7lO2S7mO2S7nO2S7oO2S7pO2S7qO2S7rO2S7sO2S7tO2S7uO2g035bS7v!ye&>!xx&7\Q3GQ7Yf]!%8@g2;!%8@42>!%8@42A!%8@42D!%8@4Q1!&=%~!&=%2XO3S7w!$s9&!&<y\1BO2S7x!&6e6!%P932PO3S7y!t$$!%>>~!%>>~!%>>:!x|s!y#]!'T'O7w!&|H$7zQ!&<{d!'S<'7x!'kJ$!'3^B!%Rg22PO4S7{!t8$!%Rj~!%RjX6oQ4|Q33O1S7|O2S7}!'3`m!yVp!%ZI$Q!|y~!|yZS7~!vL~!vL\wQ4{Q!z6~!z6ZS8!%9f$!%Y}07Y!%Y}%8!+z#$eS82!vs~!vs[!#4k@!%{>V!#4R%d!%/;G!'ay$!#;$+7!#5#@Q1!%z[+!'Ap%BO2S83!'yC%Jf0!%+6$84O!%+6&84!$}7$85Q83O!%+:$126!%]O,O1S8!'P=%!xF-!#4|~!#4|G!u^$7}!%&8'81Q6oO2O2eO=Q7XQ7^Q7uQ!#Av-qQ2mQ7]!#Av%Y!#Av~!#Av~!#AvmtO3S87!#Ave!yX$8!&Wq7!#Aa~!#Aa~!#Aa~!#Aa~!#Aa@87Q5{O3S89!#Aan88Q1r!#AaAQ!#AI~!#AI`qQ5|O2S8:!#AA%7~Q!#:+~!#:+~!#:+Q!xu&!#:+N!#36+!#:+TcO2S8;!yB%!#9z&85Q8;!#9o+Q!#9b~!#9b_8:!#9b/q!#9b-_Q7t!#9b/!#YN0!#9i%U!#9i~!#9i~!#9im!%^`$YO2O3S8<!#9qeYO2S8=!#9q~!#9q~!#9q~!#9q~!#9qV<!#?W%>!#9qo=!#TTD!#9q~!#9qasQ7|O2S8?!#9q~!#9q~!#9q\>!#9qT<!#9q\YO2S8@!yB%!#9q-@!#9q~!#9qk?!#9q/s!#9q-aQ7s!#9q/uQ33Q7`!#9j%Q!#9j~!#9j~!#9jr6t!#9j$A!#9jd6tO2S8B!#9j~!#9j~!#9j~!#9j~!#9jVA!#9j%C!#9joB!#9j~!#9j~Q1JQ6u!#9j%D!#9j~!#9j~!#9j\C!#9jTA!#9j[!#3,$E!#9j4E!#9j~!#9jkD!#9j/u!#9j-cQ7r!#9j/xQ2mQ7b!#9j%M!#9j~!#9j~!#9jsw!#9j$F!#9jewO2S8G!#9j~!#9j~!#9j~!#9j~!#9jVF!#_I%H!#9joG!#_I~!#_I~Q1JQ6x!#_I%I!#9j~!#9j~!#9j\H!#9jTF!#9j\wO2S8J!#_I4J!#9j~!#9jkI!#9j/x!#9j-dQ7q!#9j/!$8V0!#9q%I!#9q~!#9q~!#9qsz!#9q$K!#9qezO2S8L!#9q~!#9q~!#9q~!#9q~!#9qVK!#L]%M!#9qoL!#L]~!#L]~Q1JQ6{!#L]%N!#9q~!#9q~!#9q\M!#9qTK!#9q\zO2S8O!#L]4O!#9q~!#9qkN!#9q/{!#9q-eQ7pg0370!#9s'!$K&1!yj$!$4U,7|!|=&eO7!sh$fQ7o!#:[/!$KI/!#:Z%A!#:Z~!#:Z~!#:Zs}!#:Z$P!#:Ze}O2S8Q!#:Z~!#:Z~!#:Z~!#:Z~!#:ZVP!#:Z%R!#:ZoQ!#:Z~!#:Z~Q1JQ6~!#:Z%S!#:Z~!#:Z~!#:Z\R!#:ZTP!#:Z\}O2S8T!#:Z4T!#:Z~!#:ZkS!#:Z/~!#:Z-gQ7n!#9p-!$]s0!#9p%=!#9p~!#9p~!#9pr2;O2S8UO3S8V!#9sd!st%W!#9s~!#9s~!#9s~!#9s~!#9sVV!#9s%X!#9soW!#9s~!#9s~Q1JQ71!#9s%Y!#9s~!#9s~!#9s\X!#9sTV!#9s[!#3,$Z!#9s4Z!#9s~!#9skY!#9s-71!#9s-hQ7m!#9s/!$pH/!#9s%9!#9s~!#9s~!#9sr73O2S8[O3S8\!#9sd!st%]!#9s~!#9s~!#9s~!#9s~!#9sV\!#9s%^!#9so]!#9s~!#9s~Q1JQ74!#9s%_!#9s~!#9s~!#9s\^!#9sT\!#9s[!#3,$`!#9s4`!#9s~!#9sk_!#9s/4!#9s-iQ7l!#9s/!%&u/!#9s%5!#9s~!#9s~!#9sr30O2S8aO3S8b!#9sd!st%c!#9s~!#9s~!#9s~!#9s~!#9sVb!#9s%d!#9soc!#9s~!#9s~Q1JQ76!#9s%e!#9s~!#9s~!#9s\d!#9sTb!#9s[!#3,$f!#9s4f!#9s~!#9ske!#9s/6!#9s-jQ7k!#9s/!%=J0!#9t%1!#Li~!#Li~!#Lis8!#rP$g!#Lfe8O2S8h!#9q~!#9q~!#9q~!#9q~!#9qVg!#9q%i!#9qoh!#9q~!#9q~Q1JQ79!#9q%j!#9q~!#9q~!#9q\i!#9qTg!#Lf\8O2S8k!#9q4k!#9q~!#9qkj!#9q/9!#9q'!#9h,!%On0!#9h%0!#9h~!#9h~!#9hs:O2S8lO3S8m!#9ke!st$n!#9k~!#9k~!#9k~!#9k~!#9kVm!$Sd%o!#9kon!$Sd~!$Sd~Q1JQ7;!$Sd%p!#9k~!#9k~!#9k\o!#9kTm!#9k\:O2S8q!$Sd4q!#9k~!#9kkp!#9k/;!#9k%O4!s$9i2`3Z88!v&$`i2a3Z9!|U%a!-Im$n200100001012!s/$00i2b1H!sK$bi2c3Z8!+<J$c!sX+1!sX3!sS'd3Z7!':e$d!sSEe3Z6!'fA$e!sSEf3Z5!u/%f!sSEg3Z4!ui%g!sSEh3Z4!s3%h!sSEi3Z3!uW%i!sSEj3Z2!uW%j!sSEk3Z1!uW%k!sSEl2Z!uV%l!sREm2Z!s2%m!sR=Q3A!'P#$0O6Q3@!s2%1O6Q3?!s2%5O6Q3>!s2%9O6Q3=!s2%=O6Q!/5r$Q3`Q3]O3e!s6-6YO3eg038=p!'>-'_f_!+rz~!+rzZ!+RtZg039`S8rQ1=Q!s+%5?Q6dO3S8sQ6gO3S8t!#;;%6d!s7&u!+Q#1!t5BnQ4aQ8t!#5F+!#<W&!u'X!#6<$s!tI'!sjW!'_L$!#7U+!sj;!'va[8sQ8U!vC&!#8cN!sd,[O3!vN,!tnxa!tn`l!tn/!tW`!+Yy'!tWX!'zJ112Q1!/IQ$1O1S8vO2!tv-!s$+!#C+F!,h801JQ2EQ2Ef1Q6cO2S8w!'uz$8xQ1JQ6c!s4&y!+Xv+4xQ8xO2O!'bs&4zQ2Ef2!se&z!s>'f2Q4k!s3&!'w/&8z!-Wg$!s?%!sa$!s<%7!-iU'!sT130!sT8:!sT'!sQ-1b!sQ7!vG$!s$-!#ES3Ff0!'bp,!%m<+1I!+q}~!vY&5[!/\h/!v`%{!vx+!s?+!#?=$!v9/{!vg%!#?V&5[!s<&!vg9{!#gp%|!sW6!vj5{!vj%!sQ4!vj3eg03:CQ3GQ5Z!$Z%$!/H$$Q3`O2eQ1IQ1]!#Sx'1OQ8|Q33Q34p!'W2%3GQ63f_!#Gng!+i{o!#N%\!'ql\!#9h+_!+twK!#Tf,!#;#$4[!#;#%}Q!#zI$~!#TiV!'nS'0!'oJ,B!xs$w!y_%90!#O,6!'lh%M!|R,b!+<6~!+<6~!+<6B!z+r!z/t!-38Y[!-2z6!#V<O~!#i%$91!#V<e!-3,+f0!-2z,!#4U%9!%]F%9!%~@D[!{6%!-gd-!zd1!t[%!#Vw~!#VwX8|!#id$93!#Vw%6>Q!+t}~!#Hm~!#Hm2!#4a%8}!#HI$94Q!#HL&!+#8J]Q4aQ94!#HLh!zp%!,>BO!#6\+!#BW_0!+9P,95Q8y!#6t+5EQ95!#=e'AQ9!,>s/90!#@`<!'pw'!{N-J!#@`~!#@`%93!#>v'6?Q8|O!#k?%!&<,$6HQ31!#>C/O5ei2n5Csp_o!so$n!&As&`!sQ+Q6n!sO$g03;cS96!#Qh$!/u/$3HQ3_f]O6Q35Q3`!/^z&eQ!sM'!v$,b!sS&\!sS+!sB-!sY0!$s=&1!/ML$_f[!sY,!sB,!sY0!&At&!+$b'!s_%Z!s_,!sH3O3eQ2r!sh&O!/^|4Q3HQ63fZf0O1!+T8%Q!/_R$Q6H!/_S<eOCi2o3F1!-lU$oi2p3F1!#Ve$p!#\G10!#W94q2F9!s2$q!sREr2F!#X9$r!sREs2F!#8-$s!sREt2F!uf%t!#Xe1!sR6u2F!|q%u!sREv2F!#[:$v!sREw2F!+Eh$w!sREx2F!#\g$x!sREy2F!w_%y!sR?2!sR$z6Mmap_!,Og$zi2{!s6%P!s6${i2|!s6%S!s6$|i2}!s6%Z!s6$}i2~!s6%!-s3$~i305MoutcpB2130i313Mfr!s3$1i323Mzs!s3$2i334Mout!s4$3i344Minp!s4$4i354Mwin!s4$5i366Mcode!s`%6i375Mwork!s5$7i385Mlen!sD%8i393Ms!tM%9i3:4Mrod!s4$:i3;3CSb!s3$;i3<5Csp47!s5$<i3=3CP!u{$3=i3>3CI!s3%>i3?3CI!v,$3?i3@3CS!s@%@i3A3CS!s@%Ai3B3CSI!s3$Bi3C3CZ!sM%Ci3D3CZO!s3$Di3E3CZ!sM%Ei3F3CZ!vx$3Fi3G3Cf!sZ%Gi3H3Cf!t%%Hi3I3Cf!sZ%Ii3J3Cf!sZ%Ji3K3Cf!wQ$3Ki3L3Co!sg%Li3M3Co!sg%Mi3N3Co!sg%Ni3O3Co!sg%Oi3P3Co!sg%Pi3Q7Cnofas!w\%Qi3R6Chook!vz%Ri3S5CTOT!yR$3Si3T6Cflush!s6$Ti3U3CWB!s3$Ui3V3CP!sP%Vi3W3CI!s3%Wi3X2C!tN%Xi3Y3CZ!tu%Yi3Z3Cs!xr%Zi3[4Cre!tX%[i3\4HputpB013\i3]2HM!s2$]i3^1m!s1$^i3_1!s<%_i3`1r!s1$`i3a1c!s1$!/&w$To").
Qed.

  (* [comment removed for export] *)
  Lemma LMEM_store_fscratch : forall s c r M (o : Z) bs,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    ((o = 64 \/ o = 112) /\ length bs = 8%nat) ->
    LMEM v (mkW s c r) (wbytes M (zw (cv_sp v - 224 + o)) bs).
  Proof.
    intros s c r M o bs HM Hput [Ho Hl].
    open_ictx C. open_lmem HM.
    assert (Hl' : Z.of_nat (length bs) = 8) by (rewrite Hl; reflexivity).
    constructor; cbn [w_s w_c w_r].
    - intros x Hx. rewrite wbytes_inside; [exact (Mrod x Hx) | lia | lia |]. unfold ROD6P_LO, ROD6P_HI in Hx. clear - Hx Csp Ho Hl'. lia.
    - unfold is6_scalars in *. apply (fields_write_other DPImg.psegs _ _ is6_layout _ is6_SIZE _ _ Msc is6_layout_within); [lia | unfold is6_SIZE; lia | lia | lia |].
      unfold sep in CfS. unfold is6_SIZE. clear - CfS Csp CS Ho Hl'. lia.
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mlens); [cbn; lia | lia | lia | lia | lia | unfold sep in CfS; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mwork); [cbn; lia | lia | lia | lia | lia | unfold sep in CfS; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mcodes); [cbn; lia | lia | lia | lia | lia | unfold sep in CfS; lia].
    - intros Hwn. apply (cells_write_other _ _ _ _ _ _ _ _ _ (Mwin Hwn)); [cbn; lia | lia | lia | lia | lia |]. unfold sep in CfW. lia.
    - destruct (Z.eq_dec (cv_NI v) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Minp); [cbn; lia | lia | lia | lia | lia |]. specialize (CfI ltac:(lia)). unfold sep in CfI. lia.
    - destruct (Z.eq_dec (ir_put r) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mout); [cbn; lia | lia | lia | lia | lia |]. specialize (CfP ltac:(lia)). unfold sep in CfP. lia.
    - apply izs6p_other; [exact Mzs | lia | lia | unfold sep in CfZ; lia].
    - apply iframe6p_other; [exact Mfr | lia | lia | unfold iframe6p_ok, INF_FRAME; lia].
    - (* [comment removed for export] *) pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6P_TOP in Csp_o, Moutc |- *; apply (cell_write_other _ _ _ _ _ _ _ Moutc); [lia | cbn; lia | lia | lia | lia].
    - apply mapped_wbytes. exact Mmap_f.
    - apply mapped_wbytes. exact Mmap_Z.
    - apply mapped_wbytes. exact Mmap_S.
    - apply mapped_wbytes. exact Mmap_P.
    - intros Hwn. apply mapped_wbytes. exact (Mmap_W Hwn).
  Qed.

  (* [comment removed for export] *)
  Lemma LMEM_store_outc : forall s c r r' M,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v -> ir_put r' = ir_put r -> 0 <= ir_out r' < 2 ^ 64 ->
    LMEM v (mkW s c r') (wbytes M (zw (cv_sp v - 224 + 80)) (Z_to_le_bytes 8 (ir_out r'))).
  Proof.
    intros s c r r' M HM Hput Hput' Hout'.
    open_ictx C. open_lmem HM.
    assert (Hl' : Z.of_nat (length (Z_to_le_bytes 8 (ir_out r'))) = 8) by (rewrite length_Z_to_le_bytes; reflexivity).
    constructor; cbn [w_s w_c w_r]; rewrite ?Hput'.
    - intros x Hx. rewrite wbytes_inside; [exact (Mrod x Hx) | lia | lia |]. unfold ROD6P_LO, ROD6P_HI in Hx. clear - Hx Csp Hl'. lia.
    - unfold is6_scalars in *. apply (fields_write_other DPImg.psegs _ _ is6_layout _ is6_SIZE _ _ Msc is6_layout_within); [lia | unfold is6_SIZE; lia | lia | lia |].
      unfold sep in CfS. unfold is6_SIZE. clear - CfS Csp CS Hl'. lia.
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mlens); [cbn; lia | lia | lia | lia | lia | unfold sep in CfS; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mwork); [cbn; lia | lia | lia | lia | lia | unfold sep in CfS; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mcodes); [cbn; lia | lia | lia | lia | lia | unfold sep in CfS; lia].
    - intros Hwn. apply (cells_write_other _ _ _ _ _ _ _ _ _ (Mwin Hwn)); [cbn; lia | lia | lia | lia | lia |]. unfold sep in CfW. lia.
    - destruct (Z.eq_dec (cv_NI v) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Minp); [cbn; lia | lia | lia | lia | lia |]. specialize (CfI ltac:(lia)). unfold sep in CfI. lia.
    - destruct (Z.eq_dec (ir_put r) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mout); [cbn; lia | lia | lia | lia | lia |]. specialize (CfP ltac:(lia)). unfold sep in CfP. lia.
    - apply izs6p_other; [exact Mzs | lia | lia | unfold sep in CfZ; lia].
    - apply iframe6p_other; [exact Mfr | lia | lia | unfold iframe6p_ok, INF_FRAME; lia].
    - (* [comment removed for export] *) unfold INF_FRAME. apply cell_write_same; [lia | cbn; lia].
    - apply mapped_wbytes. exact Mmap_f.
    - apply mapped_wbytes. exact Mmap_Z.
    - apply mapped_wbytes. exact Mmap_S.
    - apply mapped_wbytes. exact Mmap_P.
    - intros Hwn. apply mapped_wbytes. exact (Mmap_W Hwn).
  Qed.

  (* [comment removed for export] *)
  Lemma RETC_store : forall s c r M,
    RETC v (mkW s c r) (wbytes M (zw (cv_sp v - 224 + 64)) (Z_to_le_bytes 8 (ir_ret r))).
  Proof.
    intros s c r M. pose proof (ic_sp _ C) as Csp. unfold RETC, INF_FRAME, INF_SCRATCH, IMG6P_TOP in *. cbn [w_r].
    apply cell_write_same; [lia | cbn; lia].
  Qed.

  (* [comment removed for export] *)
  Lemma RETC_other : forall w M (b : Z) bs,
    RETC v w M -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
    (cv_sp v - 224 + 72 <= b \/ b + Z.of_nat (length bs) <= cv_sp v - 224 + 64) ->
    RETC v w (wbytes M (zw b) bs).
  Proof.
    intros w M b bs H Hb0 Hb1 Hd. pose proof (ic_sp _ C) as Csp. unfold RETC, INF_FRAME, INF_SCRATCH, IMG6P_TOP in *.
    apply (cell_write_other _ _ _ _ _ _ _ H); [lia | cbn; lia | lia | lia | cbn; lia].
  Qed.

  (* [comment removed for export] *)
  Lemma RETC_regs : forall w w' M, RETC v w M -> ir_ret (w_r w') = ir_ret (w_r w) -> RETC v w' M.
  Proof. intros w w' M H E. unfold RETC in *. rewrite E. exact H. Qed.

  (* [comment removed for export] *)
  Lemma LMEM_regs : forall s c r c' r' M,
    LMEM v (mkW s c r) M -> ir_put r' = ir_put r -> ir_out r' = ir_out r ->    (* [comment removed for export] *)
    ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c ->
    ic_next_in c' = ic_next_in c -> ic_avail_in c' = ic_avail_in c -> ic_next_out c' = ic_next_out c -> ic_avail_out c' = ic_avail_out c ->
    ic_total_in c' = ic_total_in c -> ic_total_out c' = ic_total_out c -> ic_msg c' = ic_msg c -> ic_adler c' = ic_adler c ->
    ic_data_type c' = ic_data_type c ->
    LMEM v (mkW s c' r') M.
  Proof.
    intros s c r c' r' M HM E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13. open_lmem HM.
    constructor; cbn [w_s w_c w_r]; rewrite ?E1, ?E2, ?E3, ?E4; try assumption.
    unfold izs6p in *. rewrite E5, E6, E7, E8, E9, E10, E11, E12, E13. exact Mzs.
  Qed.
End Stores.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition fix_regs : list reg := [2; 8; 10; 11; 22; 31; 29; 25; 20; 3; 4]%bv.   (* [comment removed for export] *)
Definition keeps_regs (K L : list reg) : bool := forallb (fun x => negb (reg_in x L)) K.

Lemma keeps_regs_in : forall K L x, keeps_regs K L = true -> In x K -> reg_in x L = false.
Proof.
  intros K L x H Hin. unfold keeps_regs in H. rewrite forallb_forall in H.
  specialize (H x Hin). destruct (reg_in x L); [discriminate H | reflexivity].
Qed.

(* [comment removed for export] *)
Lemma LFIX_frame : forall v R R' L,
  LFIX v R -> (forall rg, reg_in rg L = false -> getr R' rg = getr R rg) -> keeps_regs fix_regs L = true -> LFIX v R'.
Proof.
  intros v R R' L HF Hfr HL. unfold LFIX in *.
  destruct HF as (G2 & G25 & G10 & G11 & G21 & G31 & G29 & G24 & G19 & G3 & G4).
  assert (K : forall x, In x fix_regs -> getr R' x = getr R x)
    by (intros x Hx; apply Hfr; exact (keeps_regs_in _ _ _ HL Hx)).
  rewrite !K by (cbn; tauto). repeat split; assumption.
Qed.

(* [comment removed for export] *)
Lemma lazy34 : forall (R0 R R' : bvmap 5 word) L,
  (forall rg, reg_in rg L = false -> getr R' rg = getr R rg) -> keeps_regs [3; 4]%bv L = true ->
  getr R 3 = getr R0 3 -> getr R 4 = getr R0 4 -> getr R' 3 = getr R0 3 /\ getr R' 4 = getr R0 4.
Proof.
  intros R0 R R' L Hfr HL G3 G4.
  split.
  - rewrite (Hfr 3%bv (keeps_regs_in _ _ 3%bv HL ltac:(cbn; tauto))). exact G3.
  - rewrite (Hfr 4%bv (keeps_regs_in _ _ 4%bv HL ltac:(cbn; tauto))). exact G4.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma same_blocks_refl : forall s, same_blocks s s.
Proof. intros s. repeat split; reflexivity. Qed.
Lemma wb_frame_iff : forall a b, a * b = a * a <-> a = 0 \/ b = a.
Proof.
  intros a b. split.
  - intros E. destruct (Z.eq_dec a 0) as [ -> | NZ ]; [left; reflexivity | right]. apply (Z.mul_reg_l b a a NZ E).
  - intros [ -> | -> ]; reflexivity.
Qed.
Lemma same_blocks_wbits : forall s s', same_blocks s s' -> is_wbits s = 0 \/ is_wbits s' = is_wbits s.
Proof. intros s s' (_ & _ & W). exact (proj1 (wb_frame_iff _ _) W). Qed.
Lemma same_blocks_trans : forall s1 s2 s3, same_blocks s1 s2 -> same_blocks s2 s3 -> same_blocks s1 s3.
Proof.
  intros s1 s2 s3 (A1 & A2 & A3) (B1 & B2 & B3). unfold same_blocks. rewrite B1, B2. split; [exact A1|]. split; [exact A2|].
  apply wb_frame_iff. apply wb_frame_iff in A3. apply wb_frame_iff in B3.
  destruct A3 as [A3|A3]; [left; exact A3|]. destruct B3 as [B3|B3]; [left; congruence | right; congruence].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma mod64_lo : forall x, 0 <= x mod 2 ^ 64.
Proof. intros x. apply Z.mod_pos_bound. lia. Qed.
Lemma mod64_hi : forall x, x mod 2 ^ 64 < 18446744073709551616.
Proof. intros x. apply Z.mod_pos_bound. lia. Qed.
Lemma mod64_hi' : forall x, x mod 2 ^ 64 < 2 ^ 64.
Proof. intros x. apply Z.mod_pos_bound. lia. Qed.

(* [comment removed for export] *)
Lemma off_lit : forall b n a c x y, offimg b n -> AddrP.img_lo <= c -> a <= IMG6P_TOP -> b <= x -> y <= b + n -> (a <= x \/ y <= c).
Proof. intros b n a c x y Ho H1 H2 H3 H4. unfold offimg in Ho. lia. Qed.
Lemma off_lit' : forall (k : Z) b n a c x y, (0 < k -> offimg b n) -> 0 < k -> AddrP.img_lo <= c -> a <= IMG6P_TOP -> b <= x -> y <= b + n -> (a <= x \/ y <= c).
Proof. intros k b n a c x y Ho Hk H1 H2 H3 H4. specialize (Ho Hk). unfold offimg in Ho. lia. Qed.

End FXG.
Ltac off_side :=
  lazymatch goal with
  | |- ?a <= ?x \/ ?y <= ?c =>
      match goal with
      | Ho : offimg ?b ?n |- _ => apply (off_lit b n a c x y Ho); [cbv [IMG6P_TOP]; lia | cbv [IMG6P_TOP]; lia | lia | lia]
      | Ho : 0 < ?k -> offimg ?b ?n |- _ => apply (off_lit' k b n a c x y Ho); [lia | cbv [IMG6P_TOP]; lia | cbv [IMG6P_TOP]; lia | lia | lia]
      end
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac mod_side :=
  match goal with
  | |- 0 <= _ mod ?m => apply (proj1 (Z.mod_pos_bound _ m ltac:(lia)))
  | |- _ mod ?m < _ => eapply Z.lt_le_trans; [apply (proj2 (Z.mod_pos_bound _ m ltac:(lia))) | lia]
  | |- 0 <= _ mod ?m < _ => split; [apply (proj1 (Z.mod_pos_bound _ m ltac:(lia))) | eapply Z.lt_le_trans; [apply (proj2 (Z.mod_pos_bound _ m ltac:(lia))) | lia]]
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac sep_side :=
  lazymatch goal with
  | |- _ <= _ \/ _ <= _ =>
      match goal with
      | H : sep _ _ _ _ |- _ =>
          solve [ generalize H;
                  repeat match goal with
                         | K : 0 < ?b /\ _ |- _ => generalize K; clear K
                         | K : 0 <= ?b /\ _ |- _ => generalize K; clear K
                         | K : _ + _ + _ <= cv_sp _ /\ _ |- _ => generalize K; clear K
                         | K : 0 <= ?x |- _ => generalize K; clear K
                         | K : ?x + ?y = _ |- _ => generalize K; clear K
                         | K : ?x <= ?y <= _ |- _ => generalize K; clear K
                         end;
                  clear; intros; unfold sep, INF_FRAME, INF_SCRATCH, IMG6P_TOP in *;
                  cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia ]
      | H : 0 < ?k -> sep _ _ _ _ |- _ =>
          solve [ let H' := fresh in assert (H' := H ltac:(lia)); generalize H';
                  repeat match goal with
                         | K : 0 < ?b /\ _ |- _ => generalize K; clear K
                         | K : 0 <= ?b /\ _ |- _ => generalize K; clear K
                         | K : _ + _ + _ <= cv_sp _ /\ _ |- _ => generalize K; clear K
                         | K : 0 <= ?x |- _ => generalize K; clear K
                         | K : ?x + ?y = _ |- _ => generalize K; clear K
                         | K : ?x <= ?y <= _ |- _ => generalize K; clear K
                         end;
                  clear; intros; unfold sep, INF_FRAME, INF_SCRATCH, IMG6P_TOP in *;
                  cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia ]
      end
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
(* [comment removed for export] *)
Ltac arm_side :=
  lazymatch goal with
  | |- exists _, _ =>
      first [ assumption
            | symex_read_auto
            | match goal with H : rod6p_clear ?m |- exists bs, rdn DPImg.psegs ?m' (zw _) 4 = Some bs /\ _ => constr_eq m m'; jt_read_close H end ]
  | |- _ =>
  first [ assumption
        | reflexivity
        | lia
        | apply mod64_lo | apply mod64_hi | apply mod64_hi'
        | mod_side
        | fam_side
        | symex_auto; fail
        | off_side
        | sep_side
        | match goal with H : rod6p_clear ?m |- exists bs, rdn DPImg.psegs ?m' (zw _) 4 = Some bs /\ _ => constr_eq m m'; jt_read_close H end
        | rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia ]
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
End FXG.
Ltac by_run Hms :=
  try (lazymatch goal with |- msteps _ (mkst _ (Z_to_bv 64 ?p0) _ _) _ => let q0 := eval vm_compute in p0 in change p0 with q0 end);
  try (lazymatch goal with |- msteps _ _ (mkst _ (Z_to_bv 64 ?p1) _ _) => let q1 := eval vm_compute in p1 in change p1 with q1 end);
  change (Z_to_bv 64) with zw; symex_pc_lit; change (Z_to_bv 64) with zw in Hms;
  repeat match type of Hms with
         | context [mkst _ (zw ?z) _ _] =>
             lazymatch z with
             | Zpos _ => fail
             | Z0 => fail
             | _ => let q := eval vm_compute in z in change z with q in Hms
             end
         end;
  symex_pc_lit_in Hms; exact Hms.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma Z_to_le_bytes_add : forall n k z, Z_to_le_bytes (n + k) z = Z_to_le_bytes n z ++ Z_to_le_bytes k (Z.shiftr z (8 * Z.of_nat n)).
Proof.
  induction n as [|n IH]; intros k z.
  - cbn [Nat.add app Z.of_nat Z.mul]. rewrite Z.shiftr_0_r. reflexivity.
  - cbn [Nat.add Z_to_le_bytes app]. f_equal. rewrite IH. f_equal. f_equal.
    rewrite Z.shiftr_shiftr by lia. f_equal. lia.
Qed.
Lemma wbytes_sd_split : forall m a v,
  wbytes m (zw a) (Z_to_le_bytes 8 v) = wbytes (wbytes m (zw a) (Z_to_le_bytes 4 v)) (zw (a + 4)) (Z_to_le_bytes 4 (Z.shiftr v 32)).
Proof.
  intros m a v. change 8%nat with (4 + 4)%nat. rewrite Z_to_le_bytes_add, (AllocSim.wbytes_app m (zw a)).
  rewrite length_Z_to_le_bytes. change 4%nat with (Z.to_nat 4) at 3. rewrite <- (zw_add_nat a 4). reflexivity.
Qed.

(* [comment removed for export] *)
Lemma le4_eqm : forall a b, a mod 2 ^ 32 = b mod 2 ^ 32 -> Z_to_le_bytes 4 a = Z_to_le_bytes 4 b.
Proof.
  intros a b H. rewrite <- (SymExec.Z_to_le_bytes_mod 4 a), <- (SymExec.Z_to_le_bytes_mod 4 b). change (8 * Z.of_nat 4) with 32. rewrite H. reflexivity.
Qed.
Lemma le4_szwrap : forall a, Z_to_le_bytes 4 (szwrap 32 a) = Z_to_le_bytes 4 a.
Proof. intros a. apply le4_eqm. apply szwrap_eqm. lia. Qed.
Lemma le4_wrap32 : forall a, Z_to_le_bytes 4 (wrap32 a) = Z_to_le_bytes 4 a.
Proof. intros a. apply le4_eqm. rewrite wrap32_mod. apply Z.mod_mod. lia. Qed.
Lemma le8_wrap64 : forall a, Z_to_le_bytes 8 (wrap64 a) = Z_to_le_bytes 8 a.
Proof.
  intros a. rewrite <- (SymExec.Z_to_le_bytes_mod 8 (wrap64 a)), <- (SymExec.Z_to_le_bytes_mod 8 a). change (8 * Z.of_nat 8) with 64.
  rewrite wrap64_mod. rewrite Z.mod_mod by lia. reflexivity.
Qed.
Lemma le8_mod64 : forall a, Z_to_le_bytes 8 (a mod 2 ^ 64) = Z_to_le_bytes 8 a.
Proof. intros a. rewrite <- (SymExec.Z_to_le_bytes_mod 8 (a mod 2 ^ 64)), <- (SymExec.Z_to_le_bytes_mod 8 a). change (8 * Z.of_nat 8) with 64. rewrite Z.mod_mod by lia. reflexivity. Qed.

(* [comment removed for export] *)
Lemma hold_drop : forall h b n, 0 <= n <= b -> 0 <= h < 2 ^ b -> 0 <= h / 2 ^ n < 2 ^ (b - n).
Proof.
  intros h b n Hn Hh. pose proof (Z.pow_pos_nonneg 2 n ltac:(lia) ltac:(lia)).
  split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; [lia|]. rewrite <- Z.pow_add_r by lia. replace (n + (b - n)) with b by lia. lia.
Qed.
Lemma shiftr_div : forall h n, 0 <= n -> Z.shiftr h n = h / 2 ^ n.
Proof. intros. apply Z.shiftr_div_pow2. lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma LX_step : forall v s c r s' c' r',
  LX v (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> live_mode (is_mode s') -> is_mode s' = is_mode s ->   (* E9z window (      ): LX's wbits clause names the mode *)
  (is_flags s' = 0 \/ (is_flags s' = -1 /\ (is_mode s' = HEAD \/ is_mode s' = BAD) /\ ir_out r' = ir_left r')
   \/ (is_flags s' = -1 /\ is_wrap s' = 0) \/ ((is_wrap s' = 2 \/ is_wrap s' = 3 \/ is_wrap s' = 6 \/ is_wrap s' = 7) /\ - 2 ^ 31 <= is_flags s' < 2 ^ 31)) ->
  ir_in r' = ir_in r -> - 2 ^ 31 <= ir_ret r' < 2 ^ 31 -> -1 <= ic_msg c' <= 27 -> is_havedict s' = is_havedict s ->
  bk_ok (is_mode s') (is_back s') ->
  LX v (mkW s' c' r').
Proof.
  intros v s c r s' c' r' HX E1 E2 Hl Em Hf E3 Hr Hm E4 Hbk. unfold LX in *. cbn [w_s w_c w_r] in *.
  destruct HX as (Xwrap & Xwbits & Xlive & Xflags & Xin & Xret & Xmsg & Xhd & Xbk & Xfg).
  rewrite E1, Em in Hf. rewrite Em in Hbk, Hl. rewrite E1, E2, E3, E4, Em. repeat (split; [assumption|]). exact Xfg.
Qed.

(** E9z window (      ): LX_step when the mode may change but wbits >= 8 (no wbits-0 state involved) *)
Lemma LX_step8 : forall v s c r s' c' r',
  LX v (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> live_mode (is_mode s') -> 8 <= is_wbits s ->
  fl_guard (is_mode s) (is_mode s') = fl_guard (is_mode s') (is_mode s') ->   (* E12 (      ): no step into FLAGS *)
  (is_flags s' = 0 \/ (is_flags s' = -1 /\ (is_mode s' = HEAD \/ is_mode s' = BAD) /\ ir_out r' = ir_left r')
   \/ (is_flags s' = -1 /\ is_wrap s' = 0) \/ ((is_wrap s' = 2 \/ is_wrap s' = 3 \/ is_wrap s' = 6 \/ is_wrap s' = 7) /\ - 2 ^ 31 <= is_flags s' < 2 ^ 31)) ->   (* E12: + gzip flags *)
  ir_in r' = ir_in r -> - 2 ^ 31 <= ir_ret r' < 2 ^ 31 -> -1 <= ic_msg c' <= 27 -> is_havedict s' = is_havedict s ->
  bk_ok (is_mode s') (is_back s') ->
  LX v (mkW s' c' r').
Proof.
  intros v s c r s' c' r' HX E1 E2 Hl H8 Hg Hf E3 Hr Hm E4 Hbk. unfold LX in *. cbn [w_s w_c w_r] in *.
  destruct HX as (Xwrap & (Xwb & Xwn) & Xlive & Xflags & Xin & Xret & Xmsg & Xhd & Xbk & Xfg).
  rewrite E1 in Hf. rewrite E1, E2, E3, E4. split; [exact Xwrap|]. split.
  { split; [| exact Xwn]. right. destruct Xwb as [(W0 & _) | W8]; [lia | exact W8]. }
  repeat (split; [assumption|]).
  intros Em'. apply Xfg. unfold fl_guard in Hg. rewrite Em', Z.eqb_refl in Hg. exact Hg.
Qed.

(** E9z window (      ): LX's wbits clause at a new mode m', when a wbits-0 state may only go to HEAD or BAD *)
Lemma lxwb_to : forall (w m m' : Z) (X : Prop),
  (((w = 0 /\ (m = HEAD \/ m = BAD)) \/ 8 <= w <= 23) /\ X) -> (w = 0 -> m' = HEAD \/ m' = BAD) ->
  (((w = 0 /\ (m' = HEAD \/ m' = BAD)) \/ 8 <= w <= 23) /\ X).
Proof. intros w m m' X [[[W _] | W] HX] Hm; (split; [| exact HX]); [left; split; [exact W | exact (Hm W)] | right; exact W]. Qed.

(* [comment removed for export] *)
Lemma LX_step0 : forall v s c r s' c' r',
  LX v (mkW s c r) -> is_mode s <> HEAD -> is_mode s <> BAD ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_flags s' = is_flags s -> live_mode (is_mode s') ->
  fl_guard (is_mode s) (is_mode s') = fl_guard (is_mode s') (is_mode s') ->   (* E12 (      ): no step into FLAGS *)
  ir_in r' = ir_in r -> - 2 ^ 31 <= ir_ret r' < 2 ^ 31 -> -1 <= ic_msg c' <= 27 -> is_havedict s' = is_havedict s ->
  bk_ok (is_mode s') (is_back s') ->
  LX v (mkW s' c' r').
Proof.
  intros v s c r s' c' r' HX N1 N2 E1 E2 Ef Hl Hg E3 Hr Hm E4 Hbk.   (* E9z window (      ): direct, no LX_step *)
  unfold LX in *. cbn [w_s w_c w_r] in *.
  destruct HX as (Xwrap & (Xwb & Xwn) & Xlive & Xflags & Xin & Xret & Xmsg & Xhd & Xbk & Xfg).
  rewrite E1, E2, E3, E4, Ef. split; [exact Xwrap|]. split.
  { split; [| exact Xwn]. destruct Xwb as [(_ & [M|M]) | W8]; [exfalso; exact (N1 M) | exfalso; exact (N2 M) | right; exact W8]. }
  split; [exact Hl|]. split.
  { destruct Xflags as [X0 | [(X1 & XM & _) | [Xr | Xg]]];   (* E12 (      ): + the gzip flags disjunct *)
      [left; exact X0 | exfalso; destruct XM; contradiction | right; right; left; exact Xr | right; right; right; exact Xg]. }
  repeat (split; [assumption|]).
  intros Em'. apply Xfg. unfold fl_guard in Hg. rewrite Em', Z.eqb_refl in Hg. exact Hg.
Qed.

(* [comment removed for export] *)
End FXG.
Ltac live_mode_tac := cbn; unfold live_mode; cbv [FLAGS HCRC SYNC HEAD TIME OS EXLEN EXTRA NAME COMMENT DICTID DICT TYPE TYPEDO STORED COPY_ COPY TABLE LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM]; lia.
Ltac fg_side := let E := fresh "Efg" in intros E; exfalso; revert E; cbn;
  cbv [FLAGS HCRC SYNC HEAD TIME OS EXLEN EXTRA NAME COMMENT DICTID DICT TYPE TYPEDO STORED COPY_ COPY TABLE LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM]; lia.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
End FXG.
Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac lfix_close Hfr HR :=
  unfold LFIX, INF_FRAME;
  repeat match goal with |- _ /\ _ => split end;
  lazymatch goal with |- getr _ ?n = _ =>
    first [ rewrite (Hfr n eq_refl); assumption
          | let G := fresh "G" in symex_reg HR n as G; rewrite G; first [ reflexivity | assumption | apply zw_neg_mod | f_equal; lia ]
          | match goal with |- ?G => idtac "LFIX LEFT" G end ]
  end.
Ltac regs_via Hfr :=
  repeat match goal with |- _ /\ _ => split end;
  try (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* [comment removed for export] *)
Lemma szwrap32_of_mod32 : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> szwrap 32 (x mod 2 ^ 32) = x.
Proof.
  intros x Hx. unfold szwrap. change (2 ^ (32 - 1)) with 2147483648 in *. change (2 ^ 31) with 2147483648 in Hx. change (2 ^ 32) with 4294967296.
  Z.to_euclidean_division_equations. lia.
Qed.
Lemma mod64_nz : forall x, x <> 0 -> - 2 ^ 64 < x < 2 ^ 64 -> x mod 2 ^ 64 <> 0.
Proof. intros x Hx Hr. change (2 ^ 64) with 18446744073709551616 in *. Z.to_euclidean_division_equations. lia. Qed.
Lemma mod64_z : forall x, x = 0 -> x mod 2 ^ 64 = 0.
Proof. intros x ->. reflexivity. Qed.
Lemma land7_mod : forall b, Z.land b 7 = b mod 8.
Proof. intros b. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
(* [comment removed for export] *)
Lemma land_m8 : forall b, 0 <= b -> Z.land b (-8) = b - Z.land b 7.
Proof.
  intros b Hb. rewrite land7_mod.
  change (-8) with (Z.lnot 7).
  rewrite <- Z.ldiff_land. change 7 with (Z.ones 3). rewrite Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.to_euclidean_division_equations. lia.
Qed.
(* [comment removed for export] *)
Lemma lor8_small : forall b, 0 <= b < 8 -> Z.lor b 8 = b + 8.
Proof.
  intros b Hb.
  assert (D : Z.land b 8 = 0).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
    change 8 with (2 ^ 3). rewrite Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec 3 n) as [<-|]; [| apply andb_false_r].
    replace (Z.testbit b 3) with false; [reflexivity|]. symmetry. apply Z.testbit_false; [lia|].
    change (2 ^ 3) with 8. Z.to_euclidean_division_equations. lia. }
  rewrite <- Z.lxor_lor by exact D. symmetry. apply Z.add_nocarry_lxor. exact D.
Qed.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
End FXG.
Ltac retc_disj :=
  cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ];
  lazymatch goal with
  | |- _ <= cv_S ?v + _ \/ cv_S ?v + _ + _ <= _ =>
      match goal with CfS : sep _ _ (cv_S v) 7176, CS : 0 < cv_S v /\ _ |- _ => clear - CfS CS; unfold sep in CfS; lia end
  | |- _ <= cv_ZP ?v + _ \/ cv_ZP ?v + _ + _ <= _ =>
      match goal with CfZ : sep _ _ (cv_ZP v) 112, CZP : 0 < cv_ZP v /\ _ |- _ => clear - CfZ CZP; unfold sep in CfZ; lia end
  | |- _ <= cv_P0 ?v + _ \/ cv_P0 ?v + _ + _ <= _ =>
      match goal with CfP : 0 < cv_NO v -> sep _ _ (cv_P0 v) (cv_NO v), CP0 : 0 < cv_P0 v /\ _,
                      R1 : 0 <= ?pt, R2 : ?pt + ?lf = cv_NO v, R3 : 0 <= ?lf |- _ =>
        clear - CfP CP0 R1 R2 R3; unfold sep in CfP; lia end
  | |- _ <= cv_sp ?v - _ + _ \/ cv_sp ?v - _ + _ + _ <= _ => clear; lia     (* [comment removed for export] *)
  | |- _ => clear; lia
  end.
Ltac retc_tower C HRC :=
  repeat (apply (RETC_other _ C); [| solve [cbn; lia] | solve [cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia] | solve [retc_disj] ]);
  eapply RETC_regs; [exact HRC | reflexivity].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma arm_post_rebase : forall v s c0 r0 c1 r1 M res R' M' pc',
  ir_put r0 = ir_put r1 ->
  arm_post v (mkW s c1 r1) M res R' M' pc' -> arm_post v (mkW s c0 r0) M res R' M' pc'.
Proof.
  intros v s c0 r0 c1 r1 M res R' M' pc' Hp H. destruct res as [u w'|w'|rc w']; cbn [arm_post w_s w_r] in *; rewrite ?Hp; exact H.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Scratch.
  Variable v : icv.
  Hypothesis C : ictx v.

  Definition SCR : franges := [(cv_sp v - INF_FRAME - INF_SCRATCH, INF_SCRATCH)].

  Lemma izs6p_agree : forall F M M' c,
    izs6p v M c -> agree_out F M M' -> disj_franges F (cv_ZP v) 112 -> izs6p v M' c.
  Proof.
    intros F M M' c H Hag Hd. pose proof (ic_ZP _ C) as CZP. unfold izs6p in *.
    destruct H as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
    repeat match goal with |- _ /\ _ => split end;
      (eapply (cell_agree_out _ F M M'); [exact Hag | intros x Hx; apply Hd; cbn in Hx; lia | lia | cbn; lia | assumption]).
  Qed.

  Lemma LMEM_agree_scratch : forall s c r M M',
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    agree_out SCR M M' -> (forall x, M x <> None -> M' x <> None) ->
    LMEM v (mkW s c r) M'.
  Proof.
    intros s c r M M' HM Hput Hag Hg.
    open_ictx C. open_lmem HM. unfold SCR, INF_FRAME, INF_SCRATCH in Hag.
    assert (DJ : forall a n, (cv_sp v - 224 <= a \/ a + n <= cv_sp v - 224 - 192) -> disj_franges [(cv_sp v - 224 - 192, 192)] a n).
    { intros a n Ha x Hx [Hin|Hin]; [cbn in Hin; lia | exact Hin]. }
    constructor; cbn [w_s w_c w_r].
    - intros x Hx. rewrite (Hag x); [exact (Mrod x Hx)|]. intros [Hin|Hin]; [| exact Hin]. unfold ROD6P_LO, ROD6P_HI in Hx. clear - Hx Hin Csp. lia.
    - unfold is6_scalars in *. eapply (fields_agree_out DPImg.psegs _ M M' _ is6_layout _ is6_SIZE Msc is6_layout_within Hag); [| lia | unfold is6_SIZE; lia].
      apply DJ. unfold sep in CfS. unfold is6_SIZE. clear - CfS CS. lia.
    - eapply (cells_agree_out _ _ M M'); [exact Hag | apply DJ; unfold sep in CfS; clear - CfS CS; lia | cbn; lia | lia | lia | exact Mlens].
    - eapply (cells_agree_out _ _ M M'); [exact Hag | apply DJ; unfold sep in CfS; clear - CfS CS; lia | cbn; lia | lia | lia | exact Mwork].
    - eapply (cells_agree_out _ _ M M'); [exact Hag | apply DJ; unfold sep in CfS; clear - CfS CS; lia | cbn; lia | lia | lia | exact Mcodes].
    - intros Hwn. eapply (cells_agree_out _ _ M M'); [exact Hag | apply DJ; unfold sep in CfW; clear - CfW CWB Hwn; lia | cbn; lia | lia | lia | exact (Mwin Hwn)].
    - destruct (Z.eq_dec (cv_NI v) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      eapply (cells_agree_out _ _ M M'); [exact Hag | apply DJ; specialize (CfI ltac:(lia)); unfold sep in CfI; clear - CfI CI0; lia | cbn; lia | lia | lia | exact Minp].
    - destruct (Z.eq_dec (ir_put r) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      eapply (cells_agree_out _ _ M M'); [exact Hag | apply DJ; specialize (CfP ltac:(lia)); unfold sep in CfP; clear - CfP CP0 Hput; lia | cbn; lia | lia | lia | exact Mout].
    - eapply izs6p_agree; [exact Mzs | exact Hag | apply DJ; unfold sep in CfZ; clear - CfZ CZP; lia].
    - unfold iframe6p in *. unfold INF_FRAME in *.
      destruct Mfr as (Fsv & F104 & F96 & F88 & F72 & F56 & F48 & F40 & F32 & F24 & F16 & F8 & Fd0).
      split.
      { intros rg o Hro. pose proof (Fsv rg o Hro) as X. cbn in Hro.
        assert (Ho : 120 <= o /\ o + 8 <= 224)
          by (clear -Hro; destruct Hro as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]]]]]; injection E as <- <-; lia). clear Hro.
        eapply (cell_agree_out _ _ M M'); [exact Hag | apply DJ; lia | lia | cbn; lia | exact X]. }
      repeat match goal with |- _ /\ _ => split end;
        (eapply (cell_agree_out _ _ M M'); [exact Hag | apply DJ; lia | lia | cbn; lia | assumption]).
    - (* [comment removed for export] *) unfold INF_FRAME in *. eapply (cell_agree_out _ _ M M'); [exact Hag | apply DJ; lia | lia | cbn; lia | exact Moutc].
    - intros x Hx. apply Hg. apply Mmap_f. exact Hx.
    - intros x Hx. apply Hg. apply Mmap_Z. exact Hx.
    - intros x Hx. apply Hg. apply Mmap_S. exact Hx.
    - intros x Hx. apply Hg. apply Mmap_P. exact Hx.
    - intros Hwn x Hx. apply Hg. apply (Mmap_W Hwn). exact Hx.
  Qed.

  Lemma RETC_agree_scratch : forall w M M', RETC v w M -> agree_out SCR M M' -> RETC v w M'.
  Proof.
    intros w M M' H Hag. pose proof (ic_sp _ C) as Csp. unfold RETC, SCR, INF_FRAME, INF_SCRATCH, IMG6P_TOP in *.
    eapply (cell_agree_out _ _ M M'); [exact Hag | | lia | cbn; lia | exact H].
    intros x Hx [Hin|Hin]; [cbn in Hin; lia | exact Hin].
  Qed.

  (* [comment removed for export] *)
  Lemma agree_scratch_store : forall M M' (b : Z) bs,
    agree_out SCR M M' -> cv_sp v - INF_FRAME - INF_SCRATCH <= b -> b + Z.of_nat (length bs) <= cv_sp v - INF_FRAME ->
    agree_out SCR M (wbytes M' (zw b) bs).
  Proof.
    intros M M' b bs Hag H1 H2. pose proof (ic_sp _ C) as Csp. unfold SCR, INF_FRAME, INF_SCRATCH, IMG6P_TOP in *.
    apply agree_out_wbytes; [exact Hag | lia | lia |]. apply sub_franges_here; lia.
  Qed.
End Scratch.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma word_le_Z : forall (n : nat) (w : word), word_to_le_bytes n w = Z_to_le_bytes n (bv_unsigned w).
Proof. reflexivity. Qed.

(* [comment removed for export] *)
End FXG.
Ltac tower_cell :=
  rewrite ?word_le_Z;
  first [ apply cell_write_same; [lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia]
        | eapply cell_write_other;
          [ tower_cell
          | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | lia
          | cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia
          | cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia ] ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma is6p_scalars_win_contents : forall M S p s w,
  is6_scalars M S p (iset_window s w) = is6_scalars M S p s.
Proof. intros M S p s w. unfold is6_scalars, is6_vals, isl_vals. destruct s; reflexivity. Qed.
Lemma is6p_scalars_win_blk : forall M S p s b,
  is6_scalars M S p (iset_window_blk s b) = is6_scalars M S p s.
Proof. intros M S p s b. unfold is6_scalars, is6_vals, isl_vals. destruct s; reflexivity. Qed.

Section Win.
  Variable v : icv.
  Hypothesis C : ictx v.

  (* [comment removed for export] *)
  Lemma LMEM_blit_win : forall s c r (n : nat) (d so : Z) M,
    LMEM v (mkW s c r) M -> 0 < cv_WN v -> arr_len (is_window s) = cv_WN v ->
    0 <= d -> d + Z.of_nat n <= cv_WN v -> 0 <= so -> so + Z.of_nat n <= ir_put r -> ir_put r <= cv_NO v ->
    (forall i, 0 <= i < cv_NO v -> 0 <= arr_get (ic_outbuf c) i < 256) ->
    LMEM v (mkW (iset_window s (arr_blit (is_window s) d (ic_outbuf c) so (Z.of_nat n))) c r)
           (wbytes M (zw (cv_WB v + d)) (cbytes (arr_get (ic_outbuf c)) so n)).
  Proof.
    intros s c r n d so M HM HWN Hwl Hd0 Hdn Hso0 Hson Hput Houtb.
    open_ictx C. open_lmem HM.
    set (bs := cbytes (arr_get (ic_outbuf c)) so n).
    assert (Hlen : length bs = n) by (subst bs; apply cbytes_length).
    destruct n as [|n'].
    { cbn [cbytes] in bs. subst bs. cbn [wbytes].
      replace (arr_blit (is_window s) d (ic_outbuf c) so (Z.of_nat 0)) with (is_window s) by reflexivity.
      replace (iset_window s (is_window s)) with s by (destruct s; reflexivity). exact HM. }
    assert (HW : 0 < cv_WB v /\ cv_WB v mod 16 = 0) by (clear - CWB HWN; lia). destruct HW as (HWB0 & _).
    assert (HNO : 0 < cv_NO v) by lia.
    specialize (CPW HNO). specialize (CfW). specialize (CSW). specialize (CZW).
    constructor; cbn [w_s w_c w_r].
    - intros x Hx. rewrite wbytes_inside; [exact (Mrod x Hx) | lia | rewrite Hlen; lia |]. unfold offimg, IMG6P_TOP in CoW. unfold ROD6P_LO, ROD6P_HI in Hx. rewrite Hlen. clear - Hx CoW CWB HWN Hd0 Hdn. lia.
    - rewrite iset_head_window, is6p_scalars_win_contents. unfold is6_scalars in *.
      apply (fields_write_other DPImg.psegs _ _ is6_layout _ is6_SIZE _ _ Msc is6_layout_within); [lia | unfold is6_SIZE; lia | lia | rewrite Hlen; lia |].
      unfold sep in CSW. unfold is6_SIZE. rewrite Hlen. clear - CSW CS CWB HWN Hd0 Hdn. lia.
    - replace (is_lens (iset_window s _)) with (is_lens s) by (destruct s; reflexivity).
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mlens); [cbn; lia | lia | lia | lia | rewrite Hlen; lia | unfold sep in CSW; rewrite Hlen; clear - CSW CS CWB HWN Hd0 Hdn; lia].
    - replace (is_work (iset_window s _)) with (is_work s) by (destruct s; reflexivity).
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mwork); [cbn; lia | lia | lia | lia | rewrite Hlen; lia | unfold sep in CSW; rewrite Hlen; clear - CSW CS CWB HWN Hd0 Hdn; lia].
    - replace (is_codes (iset_window s _)) with (is_codes s) by (destruct s; reflexivity).
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mcodes); [cbn; lia | lia | lia | lia | rewrite Hlen; lia | unfold sep in CSW; rewrite Hlen; clear - CSW CS CWB HWN Hd0 Hdn; lia].
    - intros _.
      match goal with |- context [is_window (iset_window s ?w)] => replace (is_window (iset_window s w)) with w by (destruct s; reflexivity) end.
      specialize (Mwin ltac:(lia)).
      intros i Hi. rewrite arr_get_blit.
      destruct (Z_lt_le_dec i d) as [Hlo|Hge]; [| destruct (Z_lt_le_dec i (d + Z.of_nat (S n'))) as [Hin|Hhi]].
      + replace ((d <=? i) && (i <? d + Z.max 0 (Z.of_nat (S n'))) && arr_inb (is_window s) i) with false
          by (destruct (Z.leb_spec d i); [exfalso; lia | reflexivity]).
        apply cell_write_other; [exact (Mwin i Hi) | lia | cbn; lia | lia | rewrite Hlen; lia | rewrite Hlen; cbn; lia].
      + replace ((d <=? i) && (i <? d + Z.max 0 (Z.of_nat (S n'))) && arr_inb (is_window s) i) with true.
        2:{ symmetry. unfold arr_inb. rewrite Hwl. destruct (Z.leb_spec d i); [| exfalso; lia]. destruct (Z.ltb_spec i (d + Z.max 0 (Z.of_nat (S n')))); [| exfalso; lia].
            destruct (Z.leb_spec 0 i); [| exfalso; lia]. destruct (Z.ltb_spec i (cv_WN v)); [reflexivity | exfalso; lia]. }
        pose proof (memcpy_dst_cells DPImg.psegs M (cv_WB v + d) bs ltac:(lia) ltac:(rewrite Hlen; lia) (i - d) ltac:(rewrite Hlen; lia)) as Hnew.
        replace (cv_WB v + d + 1 * (i - d)) with (cv_WB v + 1 * i) in Hnew by lia.
        replace (bv_unsigned (nth (Z.to_nat (i - d)) bs (Z_to_bv 8 0))) with (arr_get (ic_outbuf c) (so + (i - d))) in Hnew; [exact Hnew|].
        subst bs. rewrite (cbytes_nth (arr_get (ic_outbuf c)) (S n') (Z.to_nat (i - d)) so) by lia.
        rewrite Z2Nat.id by lia. rewrite Z_to_bv_small; [reflexivity|]. unfold bv_modulus. cbn. pose proof (Houtb (so + (i - d)) ltac:(lia)). lia.
      + replace ((d <=? i) && (i <? d + Z.max 0 (Z.of_nat (S n'))) && arr_inb (is_window s) i) with false
          by (destruct (Z.leb_spec d i); [destruct (Z.ltb_spec i (d + Z.max 0 (Z.of_nat (S n')))); [exfalso; lia | reflexivity] | reflexivity]).
        apply cell_write_other; [exact (Mwin i Hi) | lia | cbn; lia | lia | rewrite Hlen; lia | rewrite Hlen; cbn; lia].
    - destruct (Z.eq_dec (cv_NI v) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Minp); [cbn; lia | lia | lia | lia | rewrite Hlen; lia |]. specialize (CIW ltac:(lia)). unfold sep in CIW. rewrite Hlen. clear - CIW CI0 CWB HWN Hd0 Hdn E0; lia.
    - destruct (Z.eq_dec (ir_put r) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mout); [cbn; lia | lia | lia | lia | rewrite Hlen; lia |]. unfold sep in CPW. rewrite Hlen. clear - CPW CP0 CWB HWN Hd0 Hdn Hput; lia.
    - apply (izs6p_other v C); [exact Mzs | lia | rewrite Hlen; lia | unfold sep in CZW; rewrite Hlen; clear - CZW CZP CWB HWN Hd0 Hdn; lia].
    - apply (iframe6p_other v C); [exact Mfr | lia | rewrite Hlen; lia | unfold iframe6p_ok, INF_FRAME; unfold sep in CfW; rewrite Hlen; clear - CfW Csp CWB HWN Hd0 Hdn; lia].
    - (* [comment removed for export] *) pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6P_TOP in Csp_o, Moutc |- *; apply (cell_write_other _ _ _ _ _ _ _ Moutc); [lia | cbn; lia | lia | rewrite Hlen; lia | unfold sep in CfW; rewrite Hlen; clear - CfW Csp CWB HWN Hd0 Hdn; lia].
    - apply mapped_wbytes. exact Mmap_f.
    - apply mapped_wbytes. exact Mmap_Z.
    - apply mapped_wbytes. exact Mmap_S.
    - apply mapped_wbytes. exact Mmap_P.
    - intros _. apply mapped_wbytes. apply Mmap_W. lia.
  Qed.
End Win.

(* [comment removed for export] *)
Lemma ret_ok_lit : forall z, 0 <= z < 2 ^ 64 -> z mod 2 = 0 -> ret_ok (zw z).
Proof. intros z Hz H2. apply ret_ok_even. rewrite u_zw_small by lia. exact H2. Qed.
End FXG.
