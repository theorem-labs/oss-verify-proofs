(*         TRIAL            (ZI_INFLATE_P converter route): J6S/InflArmLib6 carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require SymExec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac AllocSim.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvDec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Export IS6hp.   (* P2-B: the iset_head store lemmas (       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Export InflInvC.   (* P2-B: pinvc (image-free) *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_InflArmLib6p () := KReplay.lz_vm "#$}rI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<InflateState5icall00I!uY=Z!sD/!tg24list00C!teV4D17b3J6P9InflCtx6p5izs6pC56Stdlib6ZArith6BinInt1Z2le!wP>Z01!s`<3add!sC<6of_natC!wC<length!t'=pow!tf@2!v]25Logic2or!vWmcv_ZP!yzG1!wqlc_ZP!uO83and00!x4>t!v-9eq!s\>6moduloC9!u4U2E16MemRel4cell!uw\2DP5DPImg5psegsK!yF;3nat!~O/!sE71!xgnI!y\X!~t@:ic_next_in!t&t;ic_avail!t'{tota!t'[!w%:P0!txx!w%$out!t't<!w&+!t+{!w'%!t+Z!w+6:msg6p_addr!t~t6ic_msg!txj4cv_S!yrnfa!ssof!ssj6cv_opq!wRt8ic_adler!zTxdata_typeC8!t+U7CatExec6wbytes!#9aY:SymEx2Expr2zwK!#;g;1!#:i`@cell_write_other!#<$24Znat5Nat2Z9is_nonneg!#<M;>pow_po!sN'!#=774True!#=9=:pow!t6'4!sJ&9micromega9SatDivModCZ_mod!sP&!s,&K!#>P:1!#EQ;:comparison!tc>7!sL%eK!#F@@1I!u$5:ZM!s1';!s|%!wl$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#I-<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!#C'<!v>%!uvG3!sj<!#Ns&2!t~I3!t~E3!x]<8B!t^&!sH6!{--CZ!sT$Checker_sou!y:?bool!#R[-!sF81!t@A=!t@0!sR6!|&&4find!uxE7!}2@3!sD@!x<G6!#<,i8iframe6pC<!sv^<InflArmLib6p3FXG6Stores;!t+'_ok!#>{jic_sp!ssj9IMG6P_TOP!swlNF_FRAME!swj;INF_SCRATCH!#B]msp!{H+5Lists4List2In!|s=prod!|s?!sF$!#P=j;saved_slots!#Wv<subC!#^S?;bv_unsigned!#BHV8PropExec4getr!wFnR0!u/A7Z_to_bv!~Dkcv_flush!#[E?3!uWnNI!#By75False00C!sC77f_equal!sC86eq_ind!#AUA!#:a6!#AU:!#;5D5Psatz06!sOK!tLO!#>~E4!#dss=i!s3%_state!#e|wregs!t#Y!#Qy6LMEM00K!tus2iw!#4YX!#TmAr_p!#Vgk!|T$OC;!ssZ2DP2Zi4IS6P;is6_scalarsK!#O3U3J6S8ISLayout7is_ptrs!#aPoWB!wSt9iset_head!tvnhd!tvg6ZIface3ar!#V[t7is_lens!t#xwork!t#t8is_codes!xqw_window!xqj6ic_ret!#?0V5Hoare6ret_okK!#wpC1K!#X#<1!#>y@4BvW!#_Cj4ic!#aylic!#lpY!ss:P!sso!#40X!#4}:N!ssj8ic!#C>$!svj7ic_TOT!vWk7cv!suo8ic_hooks!svj9ic_nofast!~^no_Z!stkoffimg!tjpS!stpI!stpP!stpW!{ynd_fZ!#i\ZSymAux3sep!t_qS!suqI!suqP!suq!x;qZ!vZqZ!vZqZO!suq!vZqS!ucqS!y?qS!ucqI!tlqI!tlqP!suosp47!suj9ic_Sbel!#G}llm_ro!#NfeRod6p;rod6p_clea!#`@klm_sc!ssW!#Kf?3w_!#@yj7lm!#O]$!#}B_5cell!#NFg!#RA%7arr_get!u\n!#Q:Z!su68lm!#Q0\!{-:win!#cE73not!zLn!$9Hu8ic_inp!$6Eu3w_c!w%no!tqy!#Z&t9ic_outbuf!xhnzs!ssnfr!}Pnout!#5zt6ir!$<km8lm_map_f!#5~`6mapped!tcrZ!svrS!svrP!svrWK!svi!#m;$!#h]eRod6p8ROD6P_LO!svqHI!#8e78!#u+$_r!zOa=!$=`$_inside!$+mE7!t>aAcells!$=+-!#t|D5!#}^<mul!$3AH1!#w0J4!t^>3Pol!$Y9=6eq_dec!#z]16Specif7sum!$34$!#V-`9!v_%nil!$0Fyzs6p!$Af%!t/w>!$1O+!t2$!z|a!#6M$_!$Ee%!#99e!#EU-lenC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!t^\!v^9Bicset!#>Q%_fact!uctse!$Rdw!u,,!xXaBfield!#3?/!#{#f:is6_layout!sug8is6_vals!sslSIZE!ssgA!u_,_within!#45`:!#45$snoc!zHnA!#O\%_!yM$!~~e?!$Oi,same!$Lr<mul_1_l!uBn@!uB/!tK$!#6Mv<!#7V%!#JKd!t00?!}p%msg!#3tl!#LP2!t/&!$>6;3nat!$N}7;ZifyClasses7rew_iff!sMB5mkre!$8,87iff_sym!$Ut=7inj!t3$!$Y%]D!$p1$_!#8p0!{D`9!s7$_out!yqq7Scratch3SCR!tpa:in_frang!uac<disj!sqi@!#9@%!v[,!#3id!st/!wQx!#Bu%!sU$!t~a>cell!t},".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Unset Lia Cache. Unset Nia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
(* [comment removed for export] *)
End FXG.
Ltac irnorm := cbv beta iota delta [irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret
                                   w_s w_c w_r wset_s wset_c wset_r];
               cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac open_retc HRC := pose proof HRC as Mret; unfold RETC, INF_FRAME in Mret; cbn [w_r] in Mret.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac open_frame Mfr :=
  let X := fresh in pose proof Mfr as X; unfold iframe6p, INF_FRAME in X;
  destruct X as (Fsv & F104 & F96 & F88 & F72 & F56 & F48 & F40 & F32 & F24 & F16 & F8 & Fd0);
  rewrite ?Z.add_0_r in Fd0.   (* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac open_zs Mzs :=
  let X := fresh in pose proof Mzs as X; unfold izs6p in X;
  destruct X as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac open_fix HF :=
  let X := fresh in pose proof HF as X; unfold LFIX, INF_FRAME in X;
  destruct X as (G2 & G25 & G10 & G11 & G21 & G31 & G29 & G24 & G19 & G3 & G4).
Ltac open_vars HV :=
  let X := fresh in pose proof HV as X; unfold LVARS in X; cbn [w_r] in X;
  destruct X as (G9 & G18 & G1 & G22 & G23 & G26).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac open_pinv HP :=
  let X := fresh in pose proof HP as X; unfold pinvc in X;
  destruct X as ((PNI & PNO) & PL & PS & PX & PB & PC & _);
  cbn [w_s w_c w_r] in PS, PX, PB, PC;
  let Y := fresh in pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as Y;
  destruct Y as (SR & CI & RI & WI & CR).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac open_rinv RI :=
  let X := fresh in pose proof RI as X; unfold RINV in X;
  destruct X as (Rnx0 & Rhv0 & Rnh & Rpt0 & Rlf0 & Rpl & Rin & Rout & Routp & Rbits & Rhold);
  lazymatch type of Rhold with 0 <= ?ho < 2 ^ ?bi =>
    assert (Rhold64 : 0 <= ho < 2 ^ 64)
      by (clear - Rhold Rbits; pose proof (Z.pow_lt_mono_r 2 bi 64 ltac:(lia) ltac:(lia)); lia)
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac open_cinv CI :=
  let X := fresh in pose proof CI as X; unfold CINV in X;
  destruct X as (Cil & Col & Cni0 & Cai0 & Cnai & Cno0 & Cao0 & Cnao & Cinb & Coutb & Cti & Cto & Cad & Cdt).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
(* [comment removed for export] *)
End FXG.
Ltac j11_symex C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  arm_symexP j11_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms.
Ltac j1011_symex C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  arm_symexP j1011_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
    ltac2:(KReplay.run1z (kr_t_InflArmLib6p ()) [] "#&nTp%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g002;Q10Q11Q15!sV%:O1pB1000g002]g0046S1;g004TS1<Q1:!s]$54S1=p,1vf3f2O3g006AS1>g006]S1?f2O2Q!s5$7;S1@f3g007XS1Ag0088S1BQ1:f2O2O1O2g008XS1Cg0095S1D!u;$!u3&EQ1DQ!t}%FO2S1G!sU$9SS1HQ1>Q1@g009mS1Ip,1vO1Q!sd&!v#,;:S1JQ1J!sx+KO1!s/%L!s,%MO2S1Nf4!t~$Q1@f4Q1AQ!to%3!to%Q!t,'O2!tM$;_p,1vp,1C!s5$<lS1Og00=GS1PQ1?!sU-S1QQ1OQ1PQ1NQ1CQ!uF&J!s%'!t[+RO1S1SO2S1T!sz$=cS1UQ!w=$>=Q!uU0!x9$VO2S1WQ1?O3S1XO2S1YO2Q!tU$>]S1Zg00?`S1[f8Q1@!sf-?O2S1\g00@hS1]Q!s%7g00AG!tf%O1S1^!s1,_!w6%AfS1`!sw%g00C3S1af7!v;$5!uc$ZQ!tF5!t~$bQ1^g00DOS1c!sX$!sV=DQ!zl%dO2S1eQ1_g00ElS1f!s^E!xm+!xb'!u3%gO1S1hO2S1iQ!u@'GIS1j!u@+HVS1k!u@DDQ!|Q%lO2S1m!uH%J3S1n!thQ!{I,o!tp'pO1S1qO2S1r!ug%KQS1s!s}H!uS$tO1S1uO2S1v!sf%LoS1wg00NAS1x!sn$!spBLO1S1yO2S1z!sh%OYS1{!{3&!s`=!}P$|!sX%PeS1}!sXD!v'24!wm'O1S1~O2S20!st%R2S21!stJp!se$22O2S23!se%S?S24!seJt!se%5O2S26!se%TMS27!wF'!u=Fo!u=-28O2S29!y6%UgS2:!so%O2!s$7!tj+g00WES2;f9g00XHS2<f7O1f6O3S2=Q1\!zy%Q!}6'Q1af8!zo2Q2=Q!|y$Q1c!sC$!sA2e!sj$f!sA7!|$&Q!{{'Q1k!t,9m!t,$n!sj7r!sj$s!sA7v!sA$wQ1x!sD$!sF4z!sF$!z-5!sC$|!sC$}!sC8!yE$Q!y@6!sC$3!sC$4!sC96!sC$7!t}'!s>+9Q1^Q2:!s>%!w{9O2f4!y-&:!wa99!#3R2;!w`,:!zR1;!w_,!s@5!w^7:!t&6!w]'!sh5!w\'!s@5!w[-:!#3$2;!wZ=f;!wY=f;!wX=f;!wW=f;!wV,:!wV,f;!wU,:O!|REf<!w+,;!t/1<!w+,!s@5!w+7;!w+3<!w+,!sh5!w+'!s@5!w+-;!w+3<!w+><!w+><!w+><!w+><!w+,;!w+-<!w+,;!w+;!sk+Q2;f=Q2<f;O1f:O3S2>!{i9<!#3E3>!wd,<!tg0!sA$!we'!sA6!wf7!t,8!wg'!sj6!wh'!sA6!wi-<!#4L3>!#4L>>!#4L>>!#4L>>!#4L>>!wn,<!wn,!s>$!wo'<O!#4L>0!xH&!w8-=!xy1?!w7,>!s@4!w67>!{v3?!w5,!sh5!w4'!s@5!w3->!{v3?!{v>?!{v>?!{v>?!{v>?!w-,>!w-,f?!w,,>O!{vCf@!vh,?!t,1@!vh9?!vh3@!vh,!sh5!vh'!s@5!vh-?!vh3@!vh>@!vh>@!vh>@!vh>@!vh,?!vh-@!vh,?!vh9!si+Q2;fAQ2<f?O1f>O3S2?!#3^8@!~W4?!{L,@!te0!sA$!wc'!sA6!wd7!t,8!we'!sj6!wf'!sA6!wg-@!#3^3!{R>!sC$!#3^<!{T>!sC$!#3^<!{V-@!wl,!s>$!wm'@O!#3^FB!vu,A!xw1C!vt9B!{Z3C!vs,B!sh4!vr'!s@5!vq-B!{Z3C!{Z>C!{Z>C!{Z>C!{Z>C!vl,B!vl,fC!vk,BO!{ZAfD!vL9C!vL3D!vL,C!tS1D!vL,!s@5!vL-C!vL3D!vL>D!vL>D!vL>D!vL>D!vL,C!vL-D!vL,C!vL7!sg+Q2;fEQ2<fCO1fBO3S2@!~~9D!}w4@!~~,D!tc0!sA$!{/'!sA6!wb7!t,8!wc'!sj6!wd'!sA6!we-D!~~4!#7h=!sC$!~~=!#7j=!sC$!~~=!#7l,D!wj,!s>$!wk'DO!~~GF!vZ9E!{>3G!vY,F!yE1G!vX,!s@5!vW-F!{>3G!{>>G!{>>G!{>>G!{>>G!vR,F!vR,fG!vQ,FO!{>?fH!uz,G!t%1H!uz,!s@5!uz-G!uz3H!uz>H!uz>H!uz>H!uz>H!uz,G!uz-H!uz,G!uz5!se+Q2;fIQ2<fGO1fFO3S2A!~89H!}14A!~8,H!ta0!sA$!~8'!sA6!z\7!t,8!wa'!sj6!wb'!sA6!wc-H!~84A!~8?A!~8?A!~8?A!~8?A!wh,H!wh,!s>$!wi'HO!~8GJ!v1,I!xs1K!v0,J!s@4!v/-J!zl3K!zl>K!zl>K!zl>K!zl>K!v&,J!v&,fK!v%,JO!zl=fL!u^,K!t#1L!u^0K!u^3L!u^>L!u^>L!u^>L!u^>L!u^,K!u^-L!u^,K!u^3!yH-;fMQ2<fKO1fJO3S2B!}J9L!|C4B!}J,L!t_0!sA$!}J'!sA6!}J7!t,8!z?'!sj6!w`'!sA6!wa-L!}J4B!}J?B!}J?B!}J?B!}J?B!wf,L!wf,!s>$!wg'LO!}JGN!un,M!xq1O!um0N!zP3O!zP>O!zP>O!zP>O!zP>O!uh,N!uh,fO!ug,NO!zP;fP!uB0O!uB3P!uB>P!uB>P!uB>P!uB>P!uB,O!uB-P!uB,O!uB1!xh-;fQQ2<fOO1fNO3S2C!|j9P!{c4C!|j,P!t]0!sA$!|j'!sA6!|j7!t,8!|j'!sj6!yz'!sA6!w_-P!|j4!#NV=!sC$!|j=!#NX=!sC$!|j=!#NZ,P!wd,!s>$!we'PO!|jGR!uS0Q!z43S!z4>S!z4>S!z4>S!z4>S!uN,R!uN,fS!uM,RO!z49fT!ty>T!ty>T!ty>T!ty>T!ty,S!ty-T!ty,S!ty/!x'-;fUQ2<fSO1fRO3S2D!|,9T!z~4D!|,,T!y#2D!|,,!sA6!|,7!t,8!|,'!sj6!|,'!sA6!yX-T!|,4!#T7=!sC$!|,=!#T9=!sC$!|,=!#T;,T!wb,!s>$!wc'TO!|,GV!yk>W!yk>W!yk>W!yk>W!u/,V!u/,fW!u-,VO!yk7fX!t[>X!t[>X!t[>X!t[,W!t[-X!t[,W!t[,!wD-;fYQ2<fWO1fVO3S2E!{F9X!z?4E!{F,X!x@2E!{F,!sA6!{F7!t,8!{F'!sj6!{F'!sA6!{F-X!{F4E!{F?E!{F?E!{F?E!{F?E!w`,X!w`,!s>$!wa'XO!{FGZ!yM>[!yM>[!yM>[!tk,Z!yM-[!tj,Z!yM6f\!t=>\!t=>\!t=,[!t=-\!t=,[!t='!v`-;f]Q2<f[O1fZO3S2F!zb9\!y[4F!zb,\!w\2F!zb,!sA6!zb7!t,8!zb'!sj6!zb'!sA6!zb-\!zb4F!zb?F!zb?F!zb?F!zb?F!w^,\!w^,!s>$!w_'\O!zbG^!y/>_!y/>_!tO,^!y/-_!tN,^!y/4f`!sw>`!sw,_!sw-`!sw,!s=$!y~2aQ2<f_O1f^O3S2G!y~9`!xw4G!y~,`!vx2G!y~,!sA6!y~7!t,8!y~'!sj6!y~'!sA6!y~-`!y~4!#b{=!sC$!y~=!#b}=!sC$!y~=!#c#,`!w\,!s>$!w]'`O!y~Gb!xi>c!t3,b!xi-c!t2,b!xi2fd!sY,c!sY-d!sY,c!u@2;feQ2<fcO1fbO3S2H!yB9d!x;4H!yB,d!sz2H!yB,!sA6!yB7!t,8!yB'!sj6!yB'!sA6!yB-d!yB4!#fC=!sC$!yB=!#fE=!sC$!yB=!#fG,d!yB/!#fH,d!yBHf!so,e!xK-g!sn,fO1O5g00YMS2I!xP,hQ2<ffO1feO3S2J!xP9gO1O2S2K!u20J!xS,gO1O5S2L!sD1!xV'!sD&M!sD1!xY7!t6&NO5S2O!sU1!x_'!ss&P!sD1!xb'!sD&Q!sD1!xe-gO1O1S2RO5S2S!sL1!xk2S2T!sF1!xn2S2U!sF0!xq3S2V!sF1!xt2S2W!sF1!x-'!u:&X!sA-!x2'!sA&YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`O2S2aO2S2bO2S2cO2g00YhS2dQ1[fh!xU&2Kfffef]g00[7!$SP%eO2S2eO1S2fQ1>Q1?Q1AQ!s7%gO2S2hg00[\S2iQ1EQ1SO2S2jQ!$ST%EO2S2k!s]'SO2!s?'TO2!$WP$S2l!s/'m!sN'!s\$ng00\DS2og00\`S2p!t,%f1O3pB0000i202HapB0120S2qQ2nQ2o!si'!t-+pB1!sF$rQ!to&FO2S2sQ!td,F!td,G!td,t!s/'u!t#&!tO&F!tO,!tI'v!tI1G!tI3wg00]D!$SX12x!sV'!$Vp'!s7'V!s1,W!sr-!t\$yf2g00^5S2zg00^Og00_5!vS'O2Q2keS2{O1S2|Q2tf5Q!s3%}Q2lp-0!$W<$_VS2~g00`6S30O1Q1<Q30O1g00`bS31Q1;f1O2S32g00a@S33Q1;!sE$a^S34g00bBS35!s;'bmS36g00cLS37Q37g00clS38g00dLS39Q!sQ&Q36Q!sG$Q!sB$e0S3:!sB;TS3;!tz%f?S3<Q1;!$XM$3=g00fbS3>g00gIS3?!sA$3O2S3@O4g00glS3AO7g00hLS3B!t/7f3O6S3CO7S3Dg00i0S3EQ37O1Q!t_9Q!tZ$Q!tJ$iRS3Fg00j9S3G!s<$@Q3=O3S3HO4Q3AO7O8g00j\!so,8O2S3Ig00k>f0f2Q!x#$l0S3Jg00lPS3KO2Q1UQ!s6$m0f0f2O2Q3KO3dg00m\!us%f1O3O4S3Li214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!zj$4i254__p!s4%5!y#%Q1!$]{$?f0O2!xg%M!z='@f!$\f%3N!{;04!s+$5f0Q1Y!{#+fiO3S3Oi267__arith!tQ$6i276__sat6!s6$7i28!s6%4!s6$8i29!s6%2!s6$9i2:!s6%3!s6$:!sL';!s<%5!s6$;!sr'<4cstr!s4$<Q2fQ2hQ2jQ2mQ2qQ2rQ2sQ2uQ2vQ2wQ2xQ2yQ!|#$Q!{x'!uz&2~Q!{q/Q32Q!{]&Q34!y'9!{?8Q3C!s@<!ys@!yc+!{S%MO2O3S3PQ!{P$n;S3Q!sG$!sD%EO2S3RQ11Q1RO!y/$!z9$Q!{V:4O6O7O7S3SQ!{PI!t[%H!t='VO2S3TO3S3UQ3FQ!tY&RQ19O3S3V!{_+Q3IQ3L!zW%!zK%!zB%!z:%!z2%i2=4__p2!s4$=!wG,1Of1!zH'@f0!ux$S3WQ1TO2f2O2O2S3X!$fd$Q3N!tb&Y!#6k2!zV&!s+$=f0Q1XQ1Q!z_/4S3Z!zT%!yV%!yr%!z6%!z+/!yz/!yr&!tJ%1\Q1AQ1_O1S3[O2S3\!tR$e!z9S!z3Z!#4O@!wd$@!wV&S3]!x],]!wdC!wJ$>!~d&!s0&1!vz1f0foflO2!v^YS3^!vBW!vE5g00n^S3_!ui$1Q1;f!y3$`f1g00o<!v<$O4!vha!}D+!#9V$!$fo%2S3aO3!w'$!{['S3b!w',b!w'Ci2>4__x!{c%>!uU&!$nx$0f1O2!ya$!s7&1!uM%c!{I9>f0!$oQ+nO2O1fofkO3!wb[d!wbH!u#&!zx6!wT%`f1!wY&3O2O4S3e!wMBg00oZS3f!wiVP!wN$a!#5Q'!x>Fa!x>'!$mt%2O3S3g!|C0O7S3h!x@,!tgWU!tgO!tL%!#>z'!#6CH>i2?4__x!s:%?!w],!$vW$3W!yb%>Q3cf0!#69$i!sB'Y!$x+%Q1@f2f3O2S3jQ3NO2!y{7!s+$?!z%/l!z%$m!#6Q+hO4S3k!z5%i2@7__sat9!yn%@i2A!s7&!z3%Ai2B!s7&!zP%Bi2C8!s7$100!s8$Ci2D!s8'!uv%D!zb%!u7'\ff!u7+fQ2gO2S3lQ1\O2O2eO=Q2IQ2LQ2cQ!#LG'!#QJ,fffefY!#>eUQ!#7UXD!#<_I!#7`$!#3|'TO3S3m!#<FO!tr&!#CA1VO2S3n!#;i6Q3O!w{%!~f-!#;NH!#BB~!#BB2!#@?Pm!#@?&DQ14O1S3oO2S3pO3S3q!#7\/!vqJ!#@11!#?f+nQ!t%%r!#?f?Q!#?Qbb!}-$^O1S3sO2S3t!#?Q%3^Q!#7Wc!#7@BQ!#5]bq!#5]Tm!#5]Q!#5U2!#5<+r!#5<&3jQ3n!#53>Q!#4k&!s+$@!s+$A!s+$B!s+$C!s+$!#421t!#42&3lQ1b!#4$-MQ2b!#4$+!#^-,fffefU!#4$~!#4$g!|N%d!#;a$u!#40edO2S3v!#40~!#40~!#40Ru!#7b%w!#3uov!#7o%x!#3u~Q1eQ!#L@$y!#3m~!#3mrw!#3mTu!#3mkx!#3m-v!#3msy!#3m-e!#3m-OQ2a!#3m+iQ1_Q2NfffefQ!#3i~!#3imh!#3i$z!#3iehO2S3{!#3i~!#3i~!#3iRz!#3i%|!#3io{!#3i%}!#3i~Q1i!#3i%~!#3i~!#3ir|!#3iTz!#3ik}!#3i-{!#3is~!#3i-i!#3i-PQ2`!#3i+!#vk,fffefM!#3m~!#3mmlO2O3S40!#3melO2S41!#3m~!#3m~!#3mQ40Q3pO3S42!#3mn41!#MO$43!#3m~Q1mQ3sO2S44!#3m~!#3mq!w0&!#3mN!{=,!#3mb43!#3m,41!#3mr44!#3m-m!#3m-QQ2_!#3m+!$'<,fffefI!#3m~!#3mmq!#3m$5!#3meqO2S46!#3m~!#3m~!#3mR5!#@\$47!#3mo6!#@\$48!#3m~Q1r!#@\$49!#3m~!#3mr7!#3mT5!#3mk8!#3m-6!#3ms9!#3m-r!#3m-SQ2^!#3m+vQ1_Q2RfffefE!#3i~!#3imu!#3i$:!#3ieuO2S4;!#3i~!#3i~!#3iR:!#3i%<!#3io!$%M%4=!#3i~Q1v!#3i%>!#3i~!#3ir<!#3iT:!#3ik=!#3i-;!#3is>!#3i-v!#3i-TQ2]!#3i+!$D&/fffefA!#3o~!#3omy!#3o$?!#3oeyO2S4@!#3o~!#3o~!#3oR?!#3o%A!#3oo@!#3o%B!#3o~Q1z!#3o%C!#3o~!#3orA!#3oT?!#3okB!#3o-@!#3osC!#3o-z!#3o-UQ2\!#3o+!$PS/fffef=!#3o~!#3omF!#3o$D!#3oeFO2S4E!#3o~!#3o~!#3oRD!#3o%F!#3ooE!#3o%G!#3o~Q1|!#3o%H!#3o~!#3orF!#3oTD!#3okG!#3o-E!#3osH!#3o-|!#3o-VQ2[!#3o'!$\|0fffef9!#3o~!#3om~!#3o$I!#3oe~O2S4J!#3o~!#3o~!#3oRI!#3o%K!#3ooJ!#3o%L!#3o~Q20!#3o%M!#3o~!#3orK!#3oTI!#3okL!#3o-J!#3osM!#3o,20!#3o-WQ2Z!#3o+!$iM/fffef5!#3o~!#3ol22!#3o$N!#3od22O2S4O!#3o~!#3o~!#3oRN!#3o%P!#3ooO!#3o%Q!#3o~Q23!#3o%R!#3o~!#3orP!#3oTN!#3okQ!#3o-O!#3osR!#3o-3!#3o-XQ2Y!#3o+!$uv,fffef1!#3m~!#3mm5!#3m$S!#3me5O2S4T!#3m~!#3m~!#3mRS!#3m%U!#3moT!#3m%V!#3m~Q26!#3m%W!#3m~!#3mr!$]cT!{=,!#3mcV!#3m-T!#3msW!#3m-6!#3m'!#3d&!%&A,fffef0!#3d~!#3dm8!#3d$X!#3de8O2S4Y!#3d~!#3d~!#3dRX!$5I%Z!#3doY!$5I%[!#3d~Q29!$5I%\!#3d~!#3drZ!#3dTX!#3dk[!#3d-Y!#3ds\!#3d-9!#3d%O4!s$9i2E3Z88!t{$Ei2F3Z96!s3$Ff1f0O2n200100001012!s/$00i2G1H!sK$Gi2H3Z8!%3V$H!sX+1!sX3!sS'I3Z7!$t2$I!sSEJ3Z6!vj%J!sSEK3Z5!u/%K!sSEL3Z4!ui%L!sSEM3Z4!s3%M!sSEN3Z3!uW%N!sSEO3Z!yC&O!sSEP3Z1!uW%P!sSEQ2Z!uV%Q!sRER2Z!s2%R!sR=Q!&k<$Q2;f8Q2<f6O1f5O3f7O3ei2S3CZP!zB$Si2T2Hd!su$Ti2U3Hb!%1h$Ui2V3Hb!t7%V!tI'W2bs!s2$Wi2X1b!s1$Xi2Y1c!s1$Yi2Z1M!s1$Zo").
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
    ltac2:(KReplay.run1z (kr_t_InflArmLib6p ()) [] "#+ZFp%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g002;Q10Q11Q15!sV%:O1pB1000g0046S1;g004TS1<Q1:O1g010>S1=p,1vf2O2g006AS1>g006]S1?f2O2Q!s5$7;S1@f3g007XS1Ag0088S1BQ1:f2O2O1!sb$8XS1Cg0095S1D!u4$!u+&EQ1DQ!tv%FO2S1GO2g011Nf4Q1AQ!sm%3!sm'12op,1vp,1C!s|$<lS1HQ1>Q1@Q1@g014<g015M!sR$6^!s,$81S1Ip,1vO1O2Q1Hg00=GS1JQ!s<'Q1CQ!tU$g00;:S1KQ!s%0!tv&LO1S1M!s2%NO1S1OO2S1P!tU$=cS1QQ!v_$>=!s~-DQ!wQ%RO2S1SQ1?O3S1TO2S1U!tY$Q1;!s\$19>g019US1V!s9%O2S1Wg01:5S1X!s9%f1f0O4g01:UO3S1Yg00>]S1Zg00?`S1[f:!ux%;hS1\!tR1!yM2LO1!u=%]O1S1^!s2%_O2S1`f1O2S1ag00@hS1bQ!s%7g00AGS1c!s^%dO1S1eO1S1fO1S1g!t&'hg01<ES1iQ19g01<oS1jg01>1S1k!ti%g01?>S1l!zQ$K!y%/mO1S1n!yS$2O2S1oO5!zg%i201opB1120i211r!s1$1!vg$ZQ1[f7!xv$`!uk1K!s+'!t+&pO1S1qO1S1r!s7%sO1S1tO2S1uQ!u-$?dS!yz$vO1O5!t+B2Q!sw%wO1S1xO1S1yO1S1zO1S1{O2S1|!sz$09mS1}!szJKQ!uy%~O1S20!ts$2!s'$2O2S23!ts%A4!uW4K!s8'NO1S24!wQ%!s$,S25!tIG4O1S26O1S27!s\%8O1S29O2S2:Q1h!sV$K!sY1!s+$!t?7;!t?;]O1S2<O2S2=!sz$\g01AR!zr-4O1O2S2>!sg;yO1S2?O2S2@!sg$@g00OYS2A!{^7K!s%4qO1S2B!u#3!tB%C!vDDmO1S2DO1S2EO1S2FO1S2GO2S2H!uC%Q!yU'!s]$m!s}%I!s};7O1S2JO2S2K!uA%Q!u<5!t2%!}p$S2MO2S2N!su;xO1S2OO2S2P!su<!w~/!zy$2QO1S2R!v#1S!t18RO2S2T!t%IKQ!vE%U!w+5V!u6;5O1S2WO2S2X!t3C!sQ$Y!s|'S2ZO2S2[O5!s|3!y>$\!st=KQ!sl,O2S2]O5!#4&$!s$3!#7Z'Q1Y!t3%g00WES2^f;g00XHS2_f:O1f9O3Q1a!t@$!#4l'!#4g$!#4b1Q2^f8Q2_f7O1f6O3S2`Q1u!s_$!#414Q2`Q1|!sC$}!sC8!~{$Q!~F0!s=$!}o$!}D0!s=$!}2$!|r0!s=$!|`$!{m0!s=$!{C$!{,0!s=$!zs$!zM0!s=$!z;$!yY0!s=$!yO$!xk0!s=$!xY$!x%,!s:$!ww$!wR=O2f4!wS2f<!w;If:!w&=f:!w%=f:!w$7f:!w#7f:!v~7f:!v}7f:!v|7f:!v{7f:!vz7f:!vy7f:!vx4f:!vwD!se,;!vE>;!vE>;!vE8;!vE8;!vE8;!vE8;!vE8;!vE8;!vE8;!vE8;!vE5;!vEB!sc$!z;0Q2^f?Q2_f>O1f=!~^O<Q2_f;O1f:O3S2a!~^?a!~^?a!~^9a!~^9a!~^9a!~^9a!~^9a!~^9a!~^9a!~^9a!~^6a!~^G0!ws&=!zf>>!zf>>!zf8>!zf8>!zf8>!zf8>!zf8>!zf8>!zf8>!zf8>!zf5>!zfG!sP$?!v#>?!v#8?!v#8?!v#8?!v#8?!v#8?!v#8?!v#8?!v#8?!v#5?!v#@!sa$!}e4CQ2_fBO1fA!}eO@Q2_f?O1f>O3S2b!}e?b!}e?b!}e9b!}e9b!}e9b!}e9b!}e9b!}e9b!}e9b!}e9b!}e6b!}eOA!zH>B!zH8B!zH8B!zH8B!zH8B!zH8B!zH8B!zH8B!zH8B!zH5B!zHE!sN$C!ua8C!ua8C!ua8C!ua8C!ua8C!ua8C!ua8C!ua8C!ua5C!ua>!s_$!}%4GQ2_fFO1fE!}%ODQ2_fCO1fBO3S2c!}%?c!}%?c!}%9c!}%9c!}%9c!}%9c!}%9c!}%9c!}%9c!}%9c!}%6c!}%OE!z&8F!z&8F!z&8F!z&8F!z&8F!z&8F!z&8F!z&8F!z&5F!z&C!sL$G!uI8G!uI8G!uI8G!uI8G!uI8G!uI8G!uI8G!uI5G!uI<!s]$!|K4KQ2_fJO1fI!|KOHQ2_fGO1fFO3S2d!|K?d!|K?d!|K9d!|K9d!|K9d!|K9d!|K9d!|K9d!|K9d!|K9d!|K6d!|KOI!yj8J!yj8J!yj8J!yj8J!yj8J!yj8J!yj8J!yj5J!yjA!sJ$K!u18K!u18K!u18K!u18K!u18K!u18K!u15K!u1:!s[$!{s4OQ2_fNO1fM!{sOLQ2_fKO1fJO3S2e!{s?e!{s?e!{s9e!{s9e!{s9e!{s9e!{s9e!{s9e!{s9e!{s9e!{s6e!{sOM!yR8N!yR8N!yR8N!yR8N!yR8N!yR8N!yR5N!yR?!sH$O!tq8O!tq8O!tq8O!tq8O!tq8O!tq5O!tq8!sY$!{C4SQ2_fRO1fQ!{COPQ2_fOO1fNO3S2f!{C?f!{C?f!{C9f!{C9f!{C9f!{C9f!{C9f!{C9f!{C9f!{C9f!{C6f!{COQ!y:8R!y:8R!y:8R!y:8R!y:8R!y:5R!y:=!sF$S!tY8S!tY8S!tY8S!tY8S!tY5S!tY6!sW$!zk4WQ2_fVO1fU!zkOTQ2_fSO1fRO3S2g!zk?g!zk?g!zk9g!zk9g!zk9g!zk9g!zk9g!zk9g!zk9g!zk9g!zk6g!zkOU!xz8V!xz8V!xz8V!xz8V!xz5V!xz;!sD$W!tA8W!tA8W!tA8W!tA5W!tA4!sU$!z;4[Q2_fZO1fY!z;OXQ2_fWO1fVO3S2h!z;?h!z;?h!z;9h!z;9h!z;9h!z;9h!z;9h!z;9h!z;9h!z;9h!z;6h!z;OY!xb8Z!xb8Z!xb8Z!xb5Z!xb9!sB$[!t%8[!t%8[!t%5[!t%2!sS$!yc4_Q2_f^O1f]!ycO\Q2_f[O1fZO3S2i!yc?i!yc?i!yc9i!yc9i!yc9i!yc9i!yc9i!yc9i!yc9i!yc9i!yc6i!ycO]!xJ8^!xJ8^!xJ5^!xJ7!s@$_!si8_!si5_!si0!y39cQ2_fbO1fa!y3O`Q2_f_O1f^O3S2j!y3?j!y3?j!y39j!y39j!y39j!y39j!y39j!y39j!y39j!y39j!y36j!y3O!#s;7f!#hS4fb!x25!s>$!#^{4f!#^z-!x[9gQ2_ffO1feO3S2k!x^MdQ2_fcO1fbO3S2l!x^?l!x^?l!x^9l!x^9l!x^9l!x^9l!x^9l!x^9l!x^9l!x^9l!x^6l!x^O!#QX4f!#I:-g00YMS2m!wz6jQ2_fiO1fh!}WMk!wg4S2n!sF1!wj2S2o!sF0!wm,S2p!s@1!wp+S2q!s@1!ws+S2r!s@1!wv+S2s!s@1!wy+S2t!s@1!w|+S2u!s@1!x#+S2v!s@1!x&+S2w!s@1!wD+S2x!s=-!wH+S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2!ww+f`f2f1f0O3!xM&j!ws-g009SS35Q1QQ1WQ!$F<&Q1DQ13!$7i12BO1S36!$7d%37O4S38!sY+f3f2O4S39O3Q!sv52W!sq's!sd%:O4S3;Q!sU:1DQ26O1S3<!$<B,!$;5%S3=O4S3>!sb?7O1S3?!sb'z!s]%@O4S3A!s]>1K!tD&!u_$C!$:^3~O1S3D!$:^'3EO4S3F!tV?EO1S3G!so&2!s]&HO4S3I!s]?UO1S3J!wC1!$=&'S3KO4S3L!sg?0O1S3MQ2MO4S3N!sP>3DO1S3O!t903!$BG'S3PO4S3Q!sg;2!s_'28!sU%RO4S3S!th?QO1S3TQ2ZO4S3U!wS?rO1S3V!th'!t/&WO4S3X!t/?!x&$Y!x&1M!uG,!tF$[!sg$g01B_S3\!#5y:!}]$>Q3Zf3O2!$Ql$f3Q2WO2Q1_O2O2f1!tO&!{m/4f3O4S3]!t-$C<S3^!tq$;!s+$!$P>%Q1;f0f0i221pi231zn2001122000120123123i241epB0124S3_!t205f4O4S3`f0O6!tQ$;Q37f4O3Q!t<=1!t27!t,'a!t,06f5O4S3bf1!t,+!~n&f6O3!s827!s8+37f7!ul%YS3c!s8%!sP$!ve'0!ve+0!ve/!tS$0S3dg00_VS3eg00`6S3fO1Q1<Q3fO1g00o<S3gQ1;!s3$a@S3h!s3'dLS3ig00bBS3j!s;'bmS3kg00cLS3lQ3lg00clS3mg00e0S3nQ!sQ&Q3kQ!sG$Q!sB%TS3o!$Uq$f?S3p!u<$ZO2S3qg00iRS3rQ!s<&7O2S3sO4g00glS3tO7Q!s}9Q!sx'j9S3u!sb$s!sk&2WO2S3vO3Q!s~+1_O2S3wO4Q3tO7O7g00j\!s},mO2S3xg00k>f0f2g00^5S3yg00l0S3zg00lPS3{O2Q1QQ!s6$m0f0f2O2Q3{O!w&$m\!t6$?f1O!zi$|i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7!x?+!uz$!$Zm%37!|$00i287__arith!s\$8f8f0O6i291H!x_$9!s+%f0O1!sG$!s0-i2:1E!sE$:f0O1!~G,3;Q3]!~X/3>!s73A!s73F!s73I!s73L!s73N!s73Q!s73S!s73U!s73X!s73[!s7&!#3u<!u]0`!u]3`!u]3`!u]3`!u]3`!u]3`!u]3`!u]3`!u]3`!u]3`!u]3`!u]3`!u]>!~k,5!~k+5!yP1!u{-bO!#5$,3_Q3;!#4S+7f6O4S3}!#5Z-:f6!sX0a!sX08f7O4S3~!#5,,2Wf8!#4n'2W!$On$!sr'9O3Q!#4v%:Q3dQ3eQ!#4B-Q!#4=%Q!#48%Q3i!~\9!~s>Q3q!~X,3:O2S40!~X&!s^BuQ1;Q40Q!#3C'!#38+Q3xQ3|!~'%!}w%!}n4:!}n,:!wD1!}c&:f0O6!}^C!}Y8>!w}&!zi/b!zi3b!zi3b!zi3b!zi3b!zi3b!zi3b!zi3b!zi3b!zi3b!zi?!uJ0}!uJ3}!uJ3}!uJ3}!uJ3}!uJ3}!uJ3}!uJ3}!uJ3}!uJ3}!uJ3}!uJ<!}3,!#7^'f7!}39>Q3~O!}32>!|Y,9f8O4S41!}3/=!|Y$!}30!sX-:f9O4S42!}3-3<f:!|~,<f;!s3,=!s3$!}3&=!}3~!}3,=O2S43!}3O3!}3Z=!}3,=!}38<!}3\A!w}&!zV/~!zV3~!zV3~!zV3~!zV3~!zV3~!zV3~!zV3~!zV3~!zV=!u7/41!u72!s72I!s73L!s73N!s73Q!s73S!s73U!s73X!s73[!s7&!u76!|e,9!|e+9!|e9AQ42O!|e2A!|3,;f:O4S44!|e/@!|3$!|e0!sX-<f;O4S45!|e/?f<!|X,?!$X&$!sr'=O!|e+@!|e~!|e,@O2S46!|eO6!|eZ@!|e,@!|e8>!|e\F!w}&!zC/2!zC32!zC32!zC32!zC32!zC32!zC32!zC32!zC;!t|04!t|34!t|34!t|34!t|34!t|34!t|34!t|34!t|34!t|8!|?,;!|?+;!|?9FQ45O!|?2F!{e,=f<O4S47!|?/E!{e$!|?0!sX->f=O4S48!|?/Cf>!|2,Cf?!s3,E!s3$!|?&E!|?~!|?,EO2S49!|?O9!|?ZE!|?,E!|?8@!|?\I!w}&!z0/5!z035!z035!z035!z035!z035!z035!z09!ti07!ti37!ti37!ti37!ti37!ti37!ti37!ti37!ti6!{q,!#>T'f=!{q9IQ4!#B?0_Q3I!{?,?f>O4S4:!{q/H!{?$!{q0!sX-@f?O4S4;!{q/Gf@!{d,G!$_O$!sr'AO!{q+H!{q~!{q,HO2S4<!{qO<!{qZH!{q,H!{q8B!{q\L!w}&!yu/8!yu38!yu38!yu38!yu38!yu38!yu7!tV0:!tV3:!tV3:!tV3:!tV3:!tV3:!tV3:!tV4!{K,?!{K+?!{K9LQ4;O!{K2L!zq,Af@O4S4=!{K/K!zq$!{K0!sX-BfAO4S4>!{K/JfB!{>,JfC!s3,K!s3$!{K&K!{K~!{K,KO2S4?!{KO?!{KZK!{K,K!{K8D!{K\N!w}&!yb/;!yb3;!yb3;!yb3;!yb3;!yb5!tC0=!tC3=!tC3=!tC3=!tC3=!tC3=!tC2!z},A!z}+A!z}9NQ4>!z}3N!zK,CfBO4S4@!z}-2M!zK$!z}0!sX-DfCO4S4A!z}/MfD!zp,M!$ep$!sr'E!z}+2M!z}~!z}+2MO2S4B!z}OB!z}Y2M!z}+2M!z}8F!z}\Q!w}&!yO/>!yO3>!yO3>!yO3>!yO3!t00@!t03@!t03@!t03@!t03@!t00!zW,C!zW+C!zW9QQ4A!zW3Q!y},EfDO4S4C!#6V-P!y}$!zW0!sX-FfEO4S4D!zW/OfF!zW,OfG!s3,P!s3$!#6V%P!#6V~!#6V'PO2S4E!zWOE!#6VYP!#6V+P!zW8H!zW\S!w}&!y</A!y<3A!y<3A!y<1!su0C!su3C!su3C!su3C!su-!z1,!#J\'fE!z19SQ4D!z13S!yW,GfFO4S4F!z1/R!yW$!z10!sX-HfGO4S4G!#l--OfH!#5U+O!$k/$!sr'I!z1,R!z1~!z1,RO2S4H!z1OH!z1ZR!z1,R!z18J!z1\U!w}&!y%/D!y%3D!y%/!sb0F!sb3F!sb3F!sb+!yc,G!yc+G!yc9UQ4G!yc3U!y1,IfHO4S4I!#<G-Z!y1$!yc0!sX-JfIO4S4J!#4n-TfJ!yV,TfK!yp,Z!s3$!#<G%Z!#<G~!#<G'ZO2S4K!ycOK!#<GYZ!#<G+Z!yc8L!yc\X!w}&!xn/G!xn,!sO0I!sO3I!sO&!y=,I!y=+I!y=9XQ4J!y=3X!xc,KfJO4S4L!#3z-WfJ!y=3!sX-LfKO4S4M!y=/VfL!y=,V!$o6$!sr'M!y=+3W!#3z~!#3z'WO2S4N!y=ON!#3zYW!#3z+W!y=8N!y=\[!w}&\!y&0[Q4L!s<$!xo,!#L1'fK!xo9[Q4M!xo3[!x=,MfLO!#j|/Z!x:$!xl0!sU-NfMO4!xi/YfN!x\,YfO!s3,Z!s3$!xi&!#3$~3rQ3q!x^N3q!x^Z!~u,3!~u9P!x^S\!x:0!#IF'f!#IE1n010!s#%!s},n20!s<'2110!s3&!sF?1!sF31!sF~!sF~!sF~!sFd!x;,2!x;+2!x;/g00YhS4OQ1[fl!%Z=$f3O2S4PQ1hQ1iQ19Q1jQ!%gJ&Q1lQ1nf4!#??$fkfjf1g00[7S4Q!%m2%jO2S4RO1S4S!t?$?Q1AQ!s7%TO2S4Ug00]D!%j/,RO2S4V!sR'!%m0,!s7%R!s1,SO2!$Q2'000S4Wg00[\S4XQ1EQ1OO2S4YQ1J!sS$EO2S4Z!sa'OO2!s?'P!sl'S4[!s/'\!sN'!s\$]g00\DS4^g00\`S4_!t,%f1O3pB0000i2;2Ha!wC$;S4`Q4]Q4^!si'P!tt-!sF$aQ!to&FO2S4bQ!td,F!td,G!td,c!s/'d!t#&!tO&F!tO,!tI'e!tI1G!tI3ff1Q3yg00^Og00_5!uZ'O2Q4ZeS4gO1S4hQ4cf4Q!s3%iQ4[p-0p-0!#6a$g01D5S4jQ3fg01DUS4kg01EAS4l!sD%EjS4!$V;$dO2S4nQ!s?$Q!s:&bQ1cO1O2S4o!s9'cO2S4pO3S4qO3g01FSS4rO2!#75&O3!$DB,n^S4s!$B:$`bS4tQ1;f2O2S4uf!#7V'O4S4vQ!$D\+a^S4w!#6t8!#7wZg00gIS4x!u6$!%o~%2S4y!#7T%S4zg00hLS4{!sp7f4O6S4|O7g00i0S4}Q3lO1Q!tsou!s+-!$E;$!$M4-!s%>KQ!$UF&!s$9S4~O2Q3wO3Q46!#:C$!u}&3O2S5!$:j&S51Q!us:5O6S52O7Q!un'!u@A!u4%?O2S5!#;Y$u!y}%G?Q1;Q50!tZ$S54Q4yO3S55!#;w&8O8!#;y:i2<4__x1!|C$<i2=4__x!$K[$=i2>4__p!sB%>i2?4__p!sB%?!{m/!#6G+1O2S56f!#M4+1@Q1@Q4~Q1_O2!$&-$57!sM%8f4!#4l+@Q1\f!#6v$S59f!v^$:!#5$0!}m$<!s+$=!s+$>!s+$?f0Q1U!#7e%<!#7e+f<!#6-'f9fnO!uf%8i2@6__sat!u|%@i2A!s6%3!s6$Ai2B!s6%2!s6$B!s<'C!s<%4!s6$C!sb'D!s<%!t&%Di2E4cstr!s4$EQ4SQ4UQ4VQ4WQ4YQ4\Q4`Q4aQ4bQ4dQ4eQ4fQ4hQ4cQ!#3_3Q4jQ3fQ4k!#370eO2Q4qO3Q!~r9Q!~I,!|OR4|!#HKGy!#Bk4S5;!z}-!tDQ5!#DuX50g00fbg00n;S5<!|$-EO2S5=Q11Q1NO1O!$:n&S5>Q52O7!|vL!ud$55!ud$S5?Q3rQ!t6%5=Q19O3S5@!|iF!|a%!|Y%!|Q%!|I8f!#?b&1!z{,S5A!|Q%58!|W$Jf1Q1PO2!#?C$!|g&5!$F;&G!|7MT!}_&<!|/<!{A%!{]%!{i/!{_/!{U%!{M&!t[%4PQ1AQ1hO1S5BO2S5C!tf$e!{lS!wF$!#KB1!#:y$1O2S5D!{GD!yP@!zz$!#7?,E!y#+5E!x7CS5F!ww$>Q1?!$Zk'?f1!#?=/<S5Gf0ftfqO2!vnZ!vOV!vR7v!vH`!{i&0Q4y!~O%!{X+S5H!vS,H!{dIS5I!{U'!{P$0f1!zv&!{a'f2O2S5J!#C+2!{+&S5Kf0!&5x+sO2O1ftfpO3!w&}!}\%!}b1!#7A=fO2!s7'nQ4oO3!#7L&!sU9g!sU0p!sU+S5L!sX&!s/8!#8A'!s$'!x^,s!ss$!s+%!|>$4O2f2!#D6+f!|V'3O2S5MO4!#8yZzQ!#8A`!#AA96O6S5N!t#Dg00oZS5O!{9[!#C#%!&5x%2S5P!s9'4O2O3S5Q!{T$4!#WJ&!t8W50!sj$P!sjC!w#:!v>97O6S5R!tGBQ!#DD'Q54!#eb&9!uO%S!#Y5+!t_h8O6!t\W2!t\%T!#Zk,!tEP9!tESq!#>F'!s$,!#4p+!xMW?!xM1!t\F!#HY+7O8!#>rJi2F4__x!$ne$Fi2G4__x4!s4$G!#?6-i2H4__p!sN%Hi2I4__p!sN%I!#4t;1HQ56Q!#?M+f5!#cD%>Q1@f4f5O2S5UQ59!s='f2f4!s2&Hf7Q1>Q5UQ1@Q59!yx%!#j0&Hf8!sC1!#~,+f9!s@03ZO2!s$/!tM+!#J,%3!#I>$4O2S5VQ2WO2!$de-f6O2Q5VO2!#A33!#A96F!s+$G!#AE-!s+$H!s+$If0!tH'!&7=$^O1S5WO2fr!#BL'!s@%2LO1S5XO2S5Y!sC2FO2S5Z!s;%U!#:K+qO2O1frf:!#BL+7flfmO;!#:Z$i2J8__sat10!xx%Ji2K!s8'!y+%Ki2L!s8'7!s8$Li2M!s8'!#;D$Mi2N!s8'9!s8$N!#;2%!vt%5Cfk!v[+kQ4TO2Q4PO2O2eO=i2O2Ho!sV$Oi2P1X!s1$Pi2Q3Hro!y`$Q!s+$0i2R2rg!s2$RQ2mQ2nQ34Q!#^a$!%M+2fffefYQ!#^;'eO2S5[O1S5!#\@'AQ!s7%]O2S5^!#MBOQ!#A'5!#DME!#:5R3O6S5_O7S5`!#J[H!#TH,!#5L+1t!#5L$a!#JU'!~_F>!}j'H!x/$7f0O2!#G+$b!v^'!|6$1!#JQ%c!t5$S5d!#Ay5>!#S+%!zA'iO3S5e!z@%!s+$!#AtN5\Q!wsR!wvt_!s@<>Q4|O7O7S5f!#OTOa!#OT%g!#Fl/!woJB!#O>1Hf!%7]$Jf0!#Nv$2O2O2S5h!#36%5dQ2WO2S5i!#Fp8!#Np257!#f{/!x4,4S5j!x4Z!#4h%uQ!#Nn$k!#Nn%!xKRQ5FQ5Gf0fofl!#LaZS5l!tEUIQ!#J30nO2O1fofk!#J3ZS5m!tTG!#<=5!#N:3!#HT$uf1Q5MO4S5n!{MC!#FN]yQ5PO3S5o!#F6/S5p!#F9]!#f;+5q!#D[Q52!t/B!tv%!#Ec&S5rO7S5s!t4SN!t4H!#E;&S5t!#E><!~{G!#7n&5WO2!#fg%!vA'Q5RO7S5u!#E1&S5v!#E4`g!t,1!u^Ga!#E4,!#\|KF!#4j/B012H!{B7!#>|$JQ1\f0!#9_%wO2S5x!#DE%0!#:1$y!#D'%3!sU'@Q5w!#DH'S5z!sF&4!sF1!#DK+!#5p&w!w'$f1!#Ct$S5{!#DM&S5|!t\'i!#wX-!#R/$}Q5d!#D:/!#D-6!#D$/!#Cz&fm!#3K+lO2O1S5~O2S60!#C_%!#E}$S61!tI$Yfm!tI%5ZfmO2S62Q5~fm!#7:+hO7S6!#41-J!s+$K!s+$L!s+$M!s+$!#B~1kff!uJ+fQ5]O2S64Q1u!#C%%Q2mQ2oQ33!#BK+!%Ia/fffefU!#=1UQ!#=-W!#AD`{O2O3S65!#ADV!#A3-5c!sr$S66!#<26Q!#@o~!#@oj!#@4P6!#hb%67!#@4e!#?t'66!#?t$68!#?t?Q!#?Qb|!#?Q$69!#?Q&lQ!#<bk!#<RE!#7>`!w9%!#7>O65!#7>|!#5c'68!#5c&5}Q66!#5ZPQ!#4XU69!#4X&64Q1|!#4N-pQ32!#4N'!%Vi&fffefQ!#4H~!#4H]!#\v+!#42]22O2S6:!#42~!#42~!#42Q5T!#42%;!#42o!#t{$S6<!#42~Q23!#42%=!#42~!#42{;!#EQ1t!#3`~6<!#3`-:!#3`~!#3`%=!#3`,23!#3`-qQ31!#3`+!%c1%fffefM!#3`~!#3`^S!#3`f9O2S6>!#3`~!#3`~!#3`RS!#3`%?!#3`o>!#3`%@!#3`~Q2:!#3`%A!#3`~!#3`<!#3U8!#U]<!#U0<!#T<S!#SHOX!#SH5NO7Q5uO7S6B!#qVe!yU%!t,-r!#Rvx!#Ra$!#RX$!#R>&Q!#Q|+X!#Q|%4O2Q5{O2S6CO!#oN-6@!#6]->!#QsS!#QG$60Q23O2S6DQ!#QA6!{9-!#7&IA!#7&-:!#7&-rQ30!#7&+!%rs%fffefI!#Q-~!#Q-l2<!#Q-$E!#7@f<O2S6F!#Q-~!#Q-~!#Q-R!$r|$S6G!#7@oF!#7@%H!#7@~Q2=!#7@%I!#7@~!#7@~!#7@&!#6~e1F!#6~52O7Q!#6y&S6J!#6|`G!#S-TE!#cF~!#7N/!#7H-1F!#7H%3O2Q!#7C&S6K!#5`&H!#7F-F!#7FV6D!#7I&:O!#a^7L!{?-!#7FII!#7F-=!#7F-sQ2~!#7F+!&&y%fffefE!#7F~!#7Fm?!#7F$M!#7Ff?O2S6N!#7F~!#7F~!#7FRM!#7F%O!#7FoN!#7F%P!#7F~Q2@!#7F%Q!#7F~!#7F;!#5FbO!#5FTM!#5F|!#4m+P!#4m-N!#TlR!#4HUQ!#4H-@!#4H-tQ2}!#4H+!&8%%fffefA!#4H~!#4HmG!#4H$R!#4HfGO2S6S!#4H~!#4H~!#4HRR!#4H%T!#4HoS!#4H%U!#4H~Q2H!#4H%V!#4H~!#4H{T!#4HTR!#4H~!#4H&U!#4H-S!#4H~!#4H%V!#4H-H!#4H-uQ2|!#4H+!&E1%fffef=!#4H~!#4HmJ!#4H$W!#4HfJO2S6X!#4H~!#4H~!#4HRW!#4H%Y!#4HoX!#4H%Z!#4H~Q2K!#4H%[!#4H~!#4H{Y!#4HTW!#4H~!#4H&Z!#4H-X!#4H~!#4H%[!#4H-K!#4H-vQ2{!#4H+!&R9%fffef9!#4H~!#4HmO!#4H$\!#4HfOO2S6]!#4H~!#4H~!#4HR\!#4H%^!#4Ho]!#4H%_!#4H~Q2P!#4H%`!#4H~!#4H{^!#4HT\!#4H~!#4H&_!#4H-]!#4H~!#4H%`!#4H-P!#4H-wQ2z!#4H+!&_A%fffef5!#4H~!#4Hl1R!#4H$a!#4He1RO2S6b!#4H~!#4H~!#4HR!$X4%6c!#4Hob!#4H%d!#4H~Q2T!#4H%e!#4H~!#4H{c!#4HTa!#4H~!#4H&d!#4H-b!#4H~!#4H%e!#4H-T!#4H-xQ2y!#4H+!&lI%fffef1!#4H~!#4Hg!|e$f!#Abf!|Y$g!#4@~!#4@~!#4@Rf!vY&h!#4@og!ve&i!#4@~Q2X!#4@%j!#4@~!#4@{h!#4@Tf!#4@~!#4@&i!#4@-g!#4@~!#4@%j!#4@-X!#4@&!#47'!&yC%fffef0!#47~!#47f53O3S6k!#AQf?O2S6l!#47~!#47~!#47Rk!#47%m!#47ol!#47%n!#47~Q2\!#47%o!#47~!#47{m!#47Tk!#47~!#47&n!#47-l!#47~!#47%o!#47-\!#47%O4!s$9i2S3Fd!%]E$Si2T2F8!s2$Tf1f0O2n21!%c;$1012!s/$0!%cY%i2U3F1!%i3$U!sSEV3F2!%2m$V!sSEW3F3!%U9$W!sSEX3F4!s3%X!sSEY3F4!uW%Y!sSEZ3F5!uW%Z!sSE[3F7!u&%[!sSE\3F8!tU%\!sSE]3F9!tU%]!sS'0!sS<^4F10!w/%^!sTE_3Fsv!s3$_!tV=Q!+W9$Q2^f7Q2_f6O1f5O3O2ei2`3Cs!&zA$`i2a3Hok!st$ai2b3Hb!%ZS$bi2c3Hb!tC%c!tI'd2bs!s2$di2e1b!s1$ei2f1M!s1$fo").
Qed.

  (* [comment removed for export] *)
  Lemma LMEM_store_scalar : forall s c r s' M off bs,
    LMEM v (mkW s c r) M ->
    0 <= off -> (off + Z.of_nat (length bs) <= 168 \/ 7160 <= off /\ off + Z.of_nat (length bs) <= 7176) -> 0 <= ir_put r <= cv_NO v ->
    is6_scalars (wbytes M (zw (cv_S v + off)) bs) (cv_S v) (ISP (cv_ZP v) (cv_WB v)) (iset_head s' (cv_hd v)) ->
    is_lens s' = is_lens s -> is_work s' = is_work s -> is_codes s' = is_codes s -> is_window s' = is_window s ->
    LMEM v (mkW s' c r) (wbytes M (zw (cv_S v + off)) bs).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflArmLib6p ()) [] "#+mIp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g01GbS10g002]g01ICQ!s3$00S11g000SS12g0011S13Q!s%1g001VS14O1O1S15O1S16O1S17!s7%8O1S19O1S1:g002;Q11Q12Q16!sE%;O1S1<pB1000g0046S1=g004TS1>Q1;O1g01J\p,1vg01KjS1?f6f5f4O3f2O3g006AS1@g006]S1Af2O2S1Bg009SS1CQ!s@$7;S1Df3g007XS1Eg0088S1FQ1;f2O2O1O2S1Gg0095S1H!uM/;:S1I!s4$!s+%!uY&JO1S1KO1S1LO1!s$%S1MO2g00<lS1NQ1@Q!so-!sd$!s%5!s>%!sy&O!s,%P!sv'!s$,S1Qf3O2!sz$G!s}4!wR3!t''!s}&RO1S1S!so'TO1S1U!t'1VO2O2O2Q!u+&Ag01M@S1Wf7O1!tD&!s2$g01NXS1Xp,1vO1O2O2g01OeS1Yg00WES1Zf6g00XHS1[Q1Dg00OYS1!w~$O1f5O2O1f4O3Q!s9'g01Q5g009mS1]!s9+R@S1^!t1'S1_g01SMS1`f7g01ThS1a!tN+4g00=cS1bg01V5S1cg01WDS1df8O1Q1df;O1O3Q1bQ!sA$X]S1ef9O1Q1ef<!sA0Z6S1ff:O1Q1ff=!sA0[PS1gf;O1Q1gf>O1O3g01\kp,1vp,1C!u{$^9g01<og01>1!u?+_:!{J$!y@$h!w|$4!s>%]g01`9Q!s;,O2dO3O2!sD$2o!t$,S1i!w['D!vo$14<g015MS1j!tF$6^S1k!s0$81S1l!v7'Q1Ng00=GS1mQ!s<'g008XS1n!yU'!y4&o!s6$!zO+!yC$pO1S1qO1S1rO1S1sO2S1tO2!v0$=g00>=S1u!t#+!sg$7O1S1vO2S1wQ1AO3S1xO2S1yO2S1zg00;_!uL,!uI$mQ1AQ!xd'!s:,D!s:+!s}$!zl${O2Q!tN,Q1u!sJ16O1S1|O2S1}!tI$O2S1~!v2$`\!tC8\!ys+20!tF-!s=&Q1VO2S21!tA3!sE+vO2S22!u\%23O2S24!t<$ah!t<6g00AfS25!tA,6!tA,!s='g01ARS27!v',tO2S28Q!#3M+5O1S29Q!sJ/m!s4+Q1nQ!x7&qO1S2:O2S2;O2S2<O2S2=O2S2>!tr$c5!tr9GIS2?!tr,@!tr-!s=&Q!~U,!v8&!#33%!s?0m!s4+Q2;O2O2S2AO2S2B!tL$dB!tL2!sf%!~K,2C!wV-^!v;+eOS2D!v;2EQ1!sS%!wg$!sE'!w\&F!w~'^!s=0G!tE&!xx'!s{/@!sj-!vl+!{z%JO1S2HO1S2IO1S2JO2S2KO2S2L!ym0!u=+!yK-!tN+!yK$M!tV&N!#6n$S2OO2S2P!v:$f\!v:6g01?dS2Q!tu0!s4&!to$OO!#7,&gl!sf9i;S2R!wg/!s4'!u]-8O1S2SO2S2T!st&jJ!st2!sw+0PeS2U!sw0!s4&Q!sd%!sU2R2S2V!sU0V!sU5!sR&S?S2W!sR0W!sR0!tk&kZ!tk,g00\DS2Xg01l!#790n9S2Y!#30,{!s<$oG!uO-2Y!~T1g020U!uo/!y<%!}&+S2ZQ2Y!}m+!s@-!#@I&21c!sf4!|-,S2[!sf$!|a5!sf+31!tn2!yX'!zj,g024?!ua/25NS2\g01;hS2]Q2]!#7A,jO2S2^Q1kO2S2_!|f$j!s4&`!v;04g026P!tK/\Q2_Q2`!vA04g027!#7q-2Z!sO,!v654!uN+8n!s[/[!s[-!v'4!s[,:=!t^8!v144g02;L!sR1!uR-!u84<[!sR=!u;6g02=j!sX>!u85g02?9!t^>!u88@Hp!vv3!u/-!tg7S2a!vJ+AWp!w#3!sd0!ts5S2b!sd+Bf!t|2!sa-!t|9D5!sX1!tm4!v6:EDp!yT4!sa4!tA6!ty+FSp!y`4!t83!sg@Gb!sg-1@!|;-!#8F,!#89$cO1S2dO2S2e!|w$I1!sa121Q2_!s@$JBp,1vQ1?f`f_f^O3f\fY!ug$KPS2ff\O1g02Lc!sL'af`f_O3S2gf]fZO4Q1Yf]!w=-_Q1`g02N0S2hQ2gO1Q!#Fu02OE!sq'bfaf`O3S2if^f[!sC$PTS2jg00?`S2kf^!#@m0MO2S2lQ1og00@hS2mQ2mg00AGS2nO1O1S2o!#K%0!s%%K!#JL%2p!s/'qg02QXS2rQ1=Q1dQ2hQ2i!sC$2O7g02Rk!tq'cfbfaO3S2sf_f\O4Q2jQ2kf_!tg1!#LE4!s+%OO1S2t!tB%u!#K~,2vO2S2wQ1oQ!u%9I!#An%x!sW'y!s/'zQ!u+&e!u+$s!u+-T:!u+'dfcfbO3S2{f`f]!u++`!u+F!#Oz'!t?'|O2S2}Q29Q!w6$Q2oO1S2~O1S30!sj-I!s/02HO1S31!sr232!u3'f!u3${!u3-UJ!u3'efdfcO3faf^!y%$VXS33Q2FO1S3!u@'b!#@/,!#KO$!ti$n!|F-!t9'gQ2hQ1?fffefdO3S35!tD'!|f+W!|'$Q35fbf_!vL+b!~=,!t247!t2/g02X>S36g02YXS37Q!t1,g02Zm!uO'gfffeO3S38fcf`!t6+c!~d-!t621Wg02\;S39Q38O1!t?-]PS3:Q37!s>&!t:&^!zv+hfgffO3S3;fdfaO4g0054S3<p,1vfd!s_$;!#Ow$2`8!s['ifhfgO3fefbO4g010>S3=!sX$!#3K$a!}p+jfifhO3S3>fffc!t,$>]S3?Q2kffQ1DQ2^Q1HQ2pO1S3@O2S3A!yU'!s%$30O1S3BO1S3CO1S3DO1S3Eg02bTS3FQ39Q3>!uN$5g02cl!tE'kfjfiO3fgfd!y1$e<S3Gfg!#<M$!uC$fA!sR'lfkfjO3fhfeO4Q3Gfh!#>t/3g02gQ!sS'mflfkO3fiff!sS%i!#<i/3g02ha!sS'nfmflO3fjfg!sS%j!#9$53g02j1!sY'ofnfmO3fkfhO4Q3!s\$l!#8:53!zR+k!u?+mfofnO3S3HQ1ZflQ1[!}}/fkO2S3IO1S3JfjO3S3KQ1:!#Er$g02lOg01<ES3LQ19f0O2S3M!#Cf$3Mg02m_!#Ep$2noS3NQ1<fnf1O1Q1<Q1bQ1<f0g00i0S3OQ1!yF$i201opB0120fAf1f0O2Q1Zfn!td3mO2S3PO1S3Qflf!#</$oMfnQ3Pflf1g00]DS3R!#:a,vO2S3S!#Mp&!#Ug,!s7%!sE$T!s4'w!#EO&!s+%S3Ug00[\S3VQ1oQ1sO2S3W!#FD&oO2S3X!sa's!#F]+t!sl'S3Y!s/'Z!sN'!s\$[Q2Xg00\`S3\!t$%f!wk$0000i212Ha!v&$1S3]Q!sS$!sd'tO2S3^!tr+!sI$_Q!tm%2dO2S3`Q!tb+2d!#I%+e!tb,!#AY%S3b!t&&!tR%2d!tR,!tL'c!tL02eO2S3d!tL1e!tL'SO2S3f!tL-S!tL,T!tL,g!s/'h!tL1S!tL5i!tL1TO2S3j!tL1k!tL':O2S3l!tL-:!tL,;!tL,m!s/'n!tL1:!tL5o!tL1;O2S3p!tL1qQ3R!#XV13r!wq'\!z%+!yv+22!yv3s!sh$!#3F'|O2S3t!sh']!zk3|!s1,}!sp3ufc!uF$[f4f0f1O2i221!y]%2S3vQ3[Q!u5$!s5$wf5g00^5S3xg00^Og00_5!z]'O2Q3XeS3yO1S3zQ3mff!t$&9!t$%!s{'{!s{$j!s{'|f:Q!s[%}Q3gfi!s[&>!s[1~!s[$d!s[&40f?!s[%41Q3afl!s[&C!s[042!s[$^!s['3fD!s[&4Q3Yp-0!s%%Q1=!s%+g01D5S45g00`6S46g01DUS47g01EAS48!sI%EjS49Q1=Q30O2S4:Q!s?$Q!s:%!#;t%O2S4;!s9'nO2S4<O3S4=O3g01FSS4>O2g00_VS4?Q46!#dX$>!s0$g00n^S4@!#a[$`bS4AQ1=f2O2S4Bf1Q!s@$Q!s;%3O2S4Cf4!s5&4O2S4DO4O4g00a@S4EQ1=!sx$a^S4Fg00bBS4G!s;'bmS4Hg00cLS4IQ4Ig00clS4Jg00dLS4KQ!sQ&Q4HQ!sG$Q!sB$e0S4L!sB;TS4M!u0%f?S4N!vv$AO2S4Og00fbS4Pg00gIS4Q!sA$!u$$R!t~$glS4SO7S4Tg00hLS4U!t27f6O6O7S4VQ3OQ4IO1Q4F!sN7Q!u59Q!u09Q!u'$Q4OQ4PQ!ti&RO2S4WO4Q!td%XQ!t_:7O6O7!t\vg00j9S4Y!tg$!s+%!vm%!#Hp4!s%8!#G'$!#om5!s$/S4ZO2S4[!t&-UO1S4\O2S4]O3!tB9!#Je$!sh'^O2S4_O3S4`g00iRS4a!vb'JO2S4b!vb+c!vb;8O6S4d!veF!x+C!tH+!#ka%2S4e!tM+f!t,,!snF!w9%RQ4eO3S4g!sl&O8!s$%g00j\!sk,!u_$hg00k>f0f2Q3xg00l0S4ig00lPS4jO2Q1bQ!s6$m0f0f2O2Q4jO3dg00m\!|6%f1O3O4S4ki234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x!#5^$7i284__x3!s4$8i294__x4!s4$9i2:4__p!s^%:i2;4__p!s^%;i2<4__p!s^%<S4l!#607!#f7'f0O2S4mf4O!#fK+!#4>$nf6O!#b~'DQ1DQ4ZQ4\O2Q!yP%o!sM%pf8!#:G&!sk%!#:Q$Df4f5O!#;I1!s+2126!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<S4qf0Q1yQ1~Q24!#</,!#Cf%p+01F!#Dd+wfxfyp+01CO;i2=7__arith!w8$=i2>7__sat57!s7$>i2?!s7&6!s7$?i2@2z!sT%@i2A!sC&5!s7$Ai2B!s7&4!s7$B!sN'C!s=&3!s7$Ci2D!s7&2!s7$D!sN'E!s=&1!s7$Ei2F!s7&0!s7$F!sN'G!s=%48!s7$Gi2H!s7&9!s7$H!sT-E!t0-C!td-A!s+$?!s+$>i2I!t7&!sx%Ig00[7S4rQ!#~C$lO2S4sO1S4!#?w'EQ4s!}@%uQ3R!#l;14vQ2C!#@z,M!#@014wQ3SQ3UQ3WQ3ZQ3]Q3_Q3`Q3bQ3cQ!#Dv+!}6$x!#CP,J!#CP+K!sz3y!#CM0J!#CM34z!#CM0!sh/!sF${Q3fQ3hQ3iQ3kQ3lQ3nQ3oQ3qQ3rQ3sQ3tQ3u!|?+!|E7!s%$45Q46Q47!#?$/3DO2S4|!s:1CO2S4}Q4=O3S4~O3Q4>O2S50!si&50Q!#?-'!#?0+!#>i&!s+/AQ1=f5O2S51f6g00o<S52Q1=O1O4f2!sL&!s8&!#?>'6O2S53O4S54O4f1Q4CO4Q!#?C%!#7QX!#6['!#9U$VO2S55O3S56Q4ag01G?S57!tY$!s+$!#7{%OO2S58Q!#:7$_O3!#8$&59!#9/_58!tC$0n;S5:Q!#<W+oO2S5;Q12Q2c!vx$!t='<!#?cz!#:]'SO2S5=!t?+>Q4dO7S5?!tG[T!#<h:9O6S5@O7S5A!#B0~!uK$!y]$B!uK+C!tb;:O6S5DO7S5E!tbx`Q4aQ58!tW+F!tW;;O6S5G!#?}Cg00oZS5H!tYV!{n%e!v@'!$35%2S5IO3S5J!y$$!zK%MO2S5K!u&+L!uq<!uA9<O6S5M!{nB!t>$55!t3+NO7O7S5O!#AnI!uC%gQ!u3%P!ss$!|^$5;Q19O3S5Q!t%+R!#B#&!s$%Q4hQ4kpB212!#;A$!#;^$5!#@`$!#@X$!#@P$!#@H&J4__x!sF%Ji2K4__x!sN%K!#@\$!#@T$!#@L$i2L4__p!#A+$Li2M4__p!sb%MS5S!#7OD1@Q1Df0!#4W%TQ2]Q2]f3!#@U+O2S5UQ1@f4Q2e!#@}+Af7O2S5V!#@j$!#AM&3O2S5Wf:O2S5X!s=,8O2S5Yf<!se+4o!s:%Zf>O2Q1C!tU&7!s<%[!y&&\Q1Nf@Q1@Q5[!to&]!#~Q$@Q1DQ5[f9O2S5^!#YG,!s+J!#B6<J!s+$K!#BB4!s+$L!s+$MS5_f0!tT$Qf}O2!#BX+2P!#>D,!#Bd2Q1E!#?2%|O2O1f}!#Bp+RfSflfofpfqfyO!#@+$=!#@g$!#@\X!#@Q$i2N!#@b%!#AK$Ni2O!s7%6!#B+$Oi2P!s7&!#BN$Pi2Q4cstr!s4$QQ4tQ4u!#@10rQ3s!yb3!#>,2!#=z1BO2S5`!#VL0~O2Q4<O3S5aO3!#>5%!#>u9EO2S5b!s:'}Q!sX?!tH+}!t=1oO2Q4;O3S5c!sc=!sZ'5`Q!sM0!#?g+!#?k<Df2Q!#?V+!#?0I!#82V!#S1I8!#Ru95dO2S5eQ4aQ5I!#4c%!#6;AIQ4P!tF7!#t|'I!#tG,!#SM$u!tL9!tP%fO2!#Q&&!#RvC!#9rV56!uT$e!uTH4[Q4aQ4R!t`L!#Z?D!#;vf5O2S5gO3S5h!uC$!#;f&!yJ_QO2S5i!ue$!#V9'5j!vjBh!#<$/!v?H!#W4'g030YS5k!{cmg!zv0S5l!zyH!#=U'g!#Fi'O7O6!#=;\!#<w%!#V05@Q5df2O2Q1mf2Q!{Q$!#;#,!$D'%5mQ5d!#:f$4Zf1!$:E'mQ!$Pk%5!#VY%!s^'4!#Ko$oQ1M!#<q+Q!#VL&5oQ!$My+@Q1Af5!sL,Df5!sc%pf7!te%7Q1DQ5pf8!$;7'B_S5q!#<%c:f0Q24!#;++qO2O1Q!#ui$6O2fr!#;6+5f[fdfnfoO:!w/$=i2R6__sat!#Ud$Ri2S!s6%!wU%Si2T!s6%!w_%T!#:=$O7O6i2U2Hx!wW$Ui2V1!s1%VQ2fQ3KO1S5reQ5refeQ1YQ3K!$/i1Q2hQ3HO1S5s!$/g/eQ3NQ1cQ1dfpO1Q1c!$#+$Q1Zfm!#w'2lO2S5tO1S5ufkO3S5vQ2l!$,K%2q!$#2$f0O2S5wO!y\%2g031=S5xQ2kfl!sT5!tE&O2Q3Ifjf=!#V$B!#T`DfaQ2XQ3vQ3wQ!#o'$d!s7${Q3|Q!#n_$g!s7$~Q40Q!#n;$jQ2XQ42Q43Q44Q3Y!#;N&!#;F'!#;5%!#;++!}A@;!}q$;!#4v'!}$9!zr$oQ1oO2f!#@2$!#A>$!#@`$!#@l$@!s+$!#@~$B!s8-!#AD$D!s8-!#Ab$F!s8-!#B-_!tk$EQ2oO1!tp$eS5y!wb~!wbN!#49%!wh3!#X3$1O2S5z!#?sZ!#Sg;3O6S5{O7S5|!#hMW5KO3S5}!#77&!#7'F!#6q'NQ4m!uN%~!#5I$!#6\%MO2S60!#]k/6!#4K/!}k'uO3S!#Fr%!yw~!ywXAQ2lO2e!yo~!yoQ!yr:!yh\5{!#>:W56Q4P!#S},2Q1rO1O3S6!#D|&!zg;4O6S63O7O7S64!#UHN5}g032MS65!#4p&NQ1=Q2qO2O3O3S6!#E?$Q!{%Q!#Tm$!#T?+Nf1!#><%5TQ1tO2f!$Tl$67!#RG%60g0330S68Q1o!tL$S69O2S6:!#RX0!{R+!#Qn$f0Q23Q20!{[/4S6;!ta$!{[~!{[XDQ2lQ!uL%<!uL$!{f~!{fOQ4lQ!#plE!#>M,ufvfwp+01AO!w1~!w1YS6!#[8$AQ3IO2eS6>Q!#oG'jO2S6?O1S6@!#6Q&EQ!s7%AO2S6BQ4vQ!#ntC4xQ4yQ4zQ!#m`HQ5SQ!#YC,{O2S6C!#YFSzO2O1S6Df!$T9+fPfQfjfmfnfofw!#YIl!s+$N!s+$O!s+$P!s+$QS6E!{-&3IQ!vO%F!{-%S6GQ6@Q!v^y!#KI/!#><3!#W@$B!#W4%S6H!#7XB!#Qp9!#ej<5j!#6s:5O6S6I!#6s$J!#6s'!#RyV!#6d$!$$6'!#8tA!#es$!#?<'7!#OCS!#O=1!#Ny'f2O2S6K!#NA11O2f3!#7U$L!sS&6:Q6K!#c+'6Kf3O2S6MQ60!#~+/!#M_6:!{p&Df{Q6DO2Q1VO2Q!{?1wO5S6!z@%!{6~!uB'<Q3I!uB%6FQ2lO2O2eO@Q1dfmO1fdO6!#M/%3K!#L57Q5s!$Le$!#Mg'e!#Mg05vQ!$Sh'2zQ!#M9+Q!#M4'!sE-!$S[&!#M4-<Q!#HS~!#HSe!#A_D!#GgY!#?t%vO2O3S6O!#GoV!#Ge02vO2S6P!#?96Q!#GS~!#GS`w!#GS~!#GS~!#GS/!#EpP6OQ!#Ek2z!#Ek&Q!#Eke!#ER+PQ!#EM%zO2S6RO2S6S!#EM?Q!#E8~!#E8`wQ!u7%T!#E8%6>Q!#=3~!#=3?!#<{D!#;}bQ!#;}S!#3J+!#;}b!#;S+S!#;S'6MQ6P!#;IDQ!#:{~!#:{0T!#:{/w!#:{'efmO1fc!#:{/!#9|5!#:{4f!#:{4}Q29Q30Q32!#:{7!sE-!$eK&!#:{-;!#a1~!#a1~!#a1-!#4O%9O2S6U!y~$U!#a<E29!sY$!#a<~!#a<_30O1!tp$e!#?d~!#?d~!#?dg|!#?d$V!#?de|O2S6W!#?d~!#?du}!#?d~!#?d~!#?d^V!#?d%6U!xu&32!#?d&X!#?doWQ68Q29!t-$S6YO2S6Z!#?d~!#?d~}Q!u7%[!#?d~!#?d~!#?dOX!#?dTV!#?dtZ!#?d/W!#?d~!#?dS[!#?d/}!#?d'ffmO1fb!#?d/!#>e5!#?d4g!#?d&!$|o&!$rR$3QflO3S6\!$||Jf!$|f,!#@>%34!#@A%m!$}iMfqO1O2Q5tfkf;f0O1!#5~eb!#5~2e!#5~2h!#5~2k!#@[u!ur&O2S6]!zz$]!#zvF!vO&!sc+!#@j6S6^!s/$!#@m~!#@mF!$ku&!t}-S6_e!#gV+kO2S6`O1S6a!#=\&EQ6`!sO%b!#5$}!#t7k!#@|F!$7~&S6cQ5{!$4k,6c!#zPR!vC$f0O2f!$t2'f!vK$d!#zL8!#ir+fkO!t-%!#4D~6aQ!w}|!#7D+!#hr=!$A4'!x=Z63!$8b[PQ!#y;+!#i'$!$O?OR!#AE&]Q4e!#A=$e!#A=/S6f!#:qM!#AF%S6g!$N50Nf!$85'D!$ww$!#x}$3!$LC+f1Q68!}h'!#y>$!#Ae87!#Ak-S6hf0Q2OQ2C!%Pt,!z;,!$er$!z;~!#8g~!#8gN!#x:GE!#kR+vfwfxp+01B!#x:~!#x:Zi!~2~!~2$!s%5!zi'!s%1!$NU72mQ3EO1S6jO2S6k!$MQ&bQ4=!$MQ'S6l!sc&!s/+!sl+!$O8+|!$f|$6m!s\+n!s\'n!$N;-S6o!$g'A51f7!$ND,2Q!$fU&!$f{/3!s627!$5~%7O2S6pO4O4!#4rD!$FS:!#3t?!$IQ$pO2S6qg033MS6rQ4!#`C&S6sO6!$JzC!$g7C!$fB[5>!s@<@!#Jb;!#7q9sQ5D!$Ks=!#=fYPQ6q!#85&5G!$L{Z!so$!$hQ'Q5M!$LE$!$LIG!$;jR=O6S6t!t#\!$gp<>O6S6u!t#]!$g@;?O6S6v!$TG[!$f=S@O6S6wQ!$eh$!#Qi+!$dt'S6x!$Nd_J!s+$Ki2W4__x!sF%W!#==-!s+$<!s+$L!s+$Mi2X4__p!sx%Xi2Y4__p!s`%Yi2Z4__p!t0%Z!#6EP1bQ1=f6Q1AO3Q!$N/&Q1@Q5m!$eN%4!$eN/6yQ1@f5!%>g$6z!#EZ+8O2S6{Q1Nf:!%ht-f9!t%$f;O!%dS'mQ1Af9O2S6|!$eU&5Yf=!$O`$!#?]$NQ4nf?!s0%6|fAO!$e{,9O2fCO!$Q?,8!ss%}!$%|&fEQ1@Q6}!$Q70DQ6}f:O2S6~!$erT!#U3<!$ex4W!#A<-!s+$!$e~/!s+$X!s+$Y!s+$Z!$3p'|O2S7!#>h,2NQ2LQ2GQ2E!#Ay4!$4&>{O2O1S71f|!#?=+@fQfRfkfnfofpfxO!#>F$!#Is~!#Is~!#>a_2mQ6jO1S7!&%9$73!sG':!$ee$74!$fz?72O2S75Q5c!sM:75Q5a!#>v&76!sE43!sE/7!sE5g0344Q1=g034]!%@T$A4!#S6%Q5b!#@X+78!sc3!#A&/!#@X&74!$gK%!s[%9!s[&!s/,8!$gu2O!$g}?!#@7$3f4!#@e+S7:!%$^'6p!#A#-!#@z-1f3!sY/;!#@ayeQ!#@Q/7<O6S7=!#93Y!#NjE5IQ55O3!#U207>Q5lO7S7!%#+Z6c!#A1k7<!u=BR!vP0!#A[v!$f\+7@!#Bf@TQ5G!#A4d!#BLE!$f0'7AQ5MO7S7B!t<}!#H6%K!$m}'S7CQ!#Bd]!tAA!%&R$!%+''7DQ!#BvF!{h^gQ4bO3S7EQ!$m/c!$l|$5!#lTH!t?&!$lyO!#`0D!tK+S7F!#D,+!#npVe!#z}+5IQ5gO3S7G!uPH!s[%7G!vw$!#3a/!%FU$S7H!%'Y^!#E^-!#EVF!#EN$!#E+P1!#E+0S7I!#C;+3Q1V!#c<$S7JQ1@!$Ej%O2S7KQ1NQ1BQ1Nf9!#Dy/3!&+y$7L!s6&!&3V$!#Dp%X!s+$nf;!#Dv0!#ED$5O2S7Mf=O2S7!#E[,:O2S7O!#E?&!#E5$!s:$P!#EI$!t{'9!s<%Q!$`Z$7R!#Ft&Qf9!#E4$7Q!$pS$7S!#EF'!t+&T!#E~,!#_,-9!sO%Df:f;O2S7U!#E}'7Uf<O2!$op$!#E{~!#E{Df!#Eb4E!#EM5!#E>/!#`z5@fV!#EN+fyO!#E2$!#EP}O@i2[3Hwn!zs$[Q1gfmO1faO6!#tt+5v!%rfTnfpfoO3O1O!#t{,eg035>S7V!%}`,AO2g035^S7W!&6j&!sB-3S7XQ33Q7XO1S7YO2Q7WQ7XQ7Y!tj&6\!%sFJQ36!#ug$O7f0Q7XQ3!#sP$A!tB$!#wU&p!$r|2oO2O1fnO3S7Z!t9<f0!t2,!#xd%i2\1z!vs$\g036>S7[!t1&o!t13nO2S7\O1fmO3S7]!uG>!t2'r!#H[$^O6!u[+f0O6i2]2E!#y%$]f0O1Q7Y!#y,%o!vDF7^Q7\fmf<!#g4ed!#g42g!#g42j!#g42mQ2XQ!#v{~!#v{G6_eS7_!ux~!uxC!$8`q!#u}JS7`!$7{+!#uh6S7af0Q2>!y_+fw!#uk/!$1a~!$1aL!w~~!w~MQ6gQ!#r0$=Q2!}X,!vX/!#r0-!vX~!vX~!vXy!#r`HG!#6:+xfyfzp+01D!#r`~!#r`Y7b!$'5+mO2S7cO1S7dQ!$'5'7c!#7o$e!#s&~!#s&H6o!#qNC3!%Y?7!#q$$!%A$I!#q,\2tO2S7f!#T'0!#p}~!#p}E5@O7S7g!sg[D!s@<G!#OtW!$N[$7fO!#p$1!#8[+x!#Ls~!#Ls7B012Y!s+$!#k3W5!#k316yQ!#jg-9O2!#JY$hQ1Nf<Q1Nf!$1a&29!sD$>!#LM+7Mf@!s0&OfB!s0&PfD!#L+$7RQ1NfFQ!#K],DQ7Qf;!$'H%S7i!#K$U!#K-s!s+$!#j'2~O2S7j!#KG,<Q28Q26!$v~/!#G}+!#j'<}!#j'$kf~!#j'-SfTfm!%QT%rfzO!#5e$!#K[}fJ!#B_~!#B_O!za,!%/f~!%/f%!$5XY!~V%!#XB'!$5X%!#Z|-T!$O-O!~&%!}U0!%-b$!$4n%!|k$0!$4g&O!%nM%f1!$O<<!{4%f0!zX-7!#AB~!#AB`O1Q2a!#=P+nO2S7lO1S7m!#=P,l!#=P$n!#=P~!#=P/!#5}9=!#o=5!#p|>!#qg2!#q&46k!#q&-o!#oV2!#>e7!#o908!$0_%8O2S7!#>]&!#o%F!#n8D!#m9[5>!#ji$!sdZ!#=$;5M!}j_!%WJ'6t!#l2_7AQ!$+|]7CQ!$+aF!sd;DQ6w!sd-!#eC0!#?Pfi2^4__x!sF%^!#4Z5B!#?^9!|VP7IQ7KQ!#?184!#?10!#5G$6O2S7q!#?;&!s:%;O2S7r!#?E&!#dU$!s:$s!#?O&1@Q7U!%,\1:!#dI%U!%Tw2;O!#e1-!#dC-:!#dC&;f<O2S7t!#@C+tf=O2!#dd$!#?o-S7u!#@D{^!#8<4!s+$!#@J5!#dX/!#@76!#@-=~!#@-$vp+01@!#dv,!#Sh3Af@fn!#@?%sf{f|!#@C~!#@C$i2_3CS!sE%_O@!z@$]f0O1i2`1si2a1ei2b1nn200112`00021112a1112bi2c2s!$VM$c!$[~,!#caKQ37!%Wo$7w!$\D&7VQ1Wfn!#e;%Q!#e6'!s;,3S7xQ33Q7xO1!sH2o!sH+y!sH$yO1!#eH,!&XX<fp!tc,:!#eF,!t#+p!t#+z!#eX57Z!t'<!#e:+:!#e:&!w&$\Q!#e0$7]!tf=!s_+!#dg%{O6Q1Wfq!#de$!wq,!ua$zO1!#dd+!u`>qO1Q7{!#db$;Q!#ak~!#akNQ7`Q!#`9$B!u4+fv!#`9~!#`9~!#`9~!#IX/!#8m>!$L#2`Q4=!%rz3!#Y48C!%rt2!#Ad&6Q51!$K-F!#?B:d!#?\W!%Yr+gO3!$Y,05@!$+q~!$'[&2x!$'[,|!#Bp^4XQ!&-?E!sd<cQ5M!sd\6t!uhBe!$%P/!#Yx-f!#ANm!$#ggNf!'2O+!&HK%1tO2f7!#Y,'qf9O2S7}!s3&;O2S7~!#@l+6O2f=O2S80Q1Nf?Q1@!%n0$!#?v&f5!#@E-!s?%!$DCG!#?fH!#}-E!#Nr$Wp+01JO1O!&'6-AQ2!#?-,!#?`5!&x?'!se'!#6S,!#hK+BO!#58$!#6^~!#6^R7bQ7dQ!#h%~!#h%-!yq7!#g{;!#P<,!#gn&5!#gn~!#gn$5g!#gc1S81!~_C!#gff!#gG[4TQ5DO7S82!#QlZC!#5z^5F!#5z^7F!$<aG!$VES6u!$V&<O!#iT~!#iT6!{mJ7L!$UE85!$UE-Q1@f6!&;j$7hQ!$TE$!$Ta%7O!&;-$NQ7P!#i:'T!#Ps$!#i0&D!#i0&!#hv~!#hvLf0Q7jQ1@!#67%BO!'C#0!%`oI!sb+!#ha8!#OF$yfzO!#5u$!#ha~I!#6L~!#6L+!yT6!#EU'6m!#EJGBf6!#6[16Q53O4S83!#EZ-;f6Q!&j1$!#6kB!#5}E!#_|Z7|Q5@!#D2_D!#D2_G!#56^!#9dB!&8f:T!#4Xo!#4R6!ygA7I!#\h&!#]Z$84f7O2S85Q7}Q7~Q80Q1NQ84Q1@f6!&bB$Q7q!#3Jo!#3D5!#[^/!~u/\!~~F!#3b&f@!~u,O!#A|$!$A3~1Q2bQ7mQ!#lu~!#lu$Q!#9O7!#3#1!#lS'!$_J'!&F+=!$_q'5`!$]L%!#m,/7!#m6,!#loE4D!#CY36!#lt%9O2!$]1/!#4-%pf5!#Ry,3!#D-%!#m8d!#?897>!#RyJ8!$Oj$!$WZ'!#Aw\>!#3gG!$XY[7|!$W|~4aQ!&x3+86!#mv^4f!#S6G8!w75!#mbt!s+$^i2d4__x!sF%d!#6FY!#6O/CQ!$Sb$1Df1f6!%1L+NQ7Tf;O2Q!$Rk$7r!$Ra&7s!$pz&5VQ1@f7!$SU$Q!#kl~!s+$d!#7$S!#Ru<!#kQ3!#79$C!#S--!#kR$!#kP$zf{f|!#C4~!#C4$i2e3CS!s3%e!#kR-!#kC8!sN$!#k=-!#ft<Q39!#k-$87!#g~,Q!#k<'g037Fflfo!%`N$7Q6=Q6E!%OL~!#DjE7o!#cJ3b!#}z+!sB7!$##:6k!$##-!#8fJ!#EO/!%0T+!#d0H!&Rl]!&pT'{O2O3S88!#|b0!siGeQ55O3S89!#CT;!#G8r@!$>U$8:!sgC!#Um[86!#:6G!w?W7G!$hc/S8;!#9uW!$hf%!&\NH!tB&!&kc'8<!$hij!tN+!sr'!v1W!z4%5J!z4N5J!$i5$8=!$h[5!#JY~!#JYC!$#r'0!|c$!%L8&5mf0O2O2Q85Q1NQ5Wf9O2S8>!s3&!%,g%5Zf=!#WY$5\!#KH&Qf7O2Q!&k^%6{!t/,7!t/$Q6}!t0%6~!#h`$!#;bu!#;PN!#;G&!&0a/!#;g'f[!&9%+fx!#g:/!#KFx8Q!'UB$Q3KQ7wO3eg038gfl!#9s$6!#9s~!#9s2!#9yA47Q4~!$8a$8?!s:&8?!%B|/8@!$PP@4!%Bx/!#9J&CO4S8A!#vEC!#3t?!&HU$!'&4,5gQ4]O3S8B!'&+-!#8Bd!'#1D!&}o~!$x6+!#8MGO!#5M_!%fR$8!${^&!$:?$!#4k~!#erV5U!#4`&n!$se$!$7,&7O2f;O2S8!$ui$@Q4o!s:$!#4n%!#4Q$6!#Y,$D!%:k'?Q1@Q8D!$7',!sQ&Q8Df8O2Q2]f9Q4\O2O2fA!#4{K!#u_k!t\%!#I;'!$mY,{O2S8E!u$&!#7@$D!'wO/4\O2S8F!'VE$!sP%!uO%EQ6DO2S8G!s4$FQ1HQ2yO1!uw-!su'8FQ3@O2S8H!sg+!s\/!&rX$!'gt'!$;r+!sc'1{!tI-!s`513Q1pO!se0!sk&!&J0L!&Iy2!&Iw~!&Iw1g011N!&Is&eO7Q!'ej$Q3KO2eQ1iQ1zg00Yh!%kK$8HQ3EQ3FfoO1!%k#$6!$/we!%Y:e!$RKr!#WLF!%7n'8I!%ez0!#CjE!#BO%!';R$R!#8D%J!%zt&@!#JV$!#FM&!%fpU4o!%fp0!|f%f!|_%!{v&L!$RW6!#?i%!zX&fx!$7$~!$7$~!$7$?!z/i!z2s!&b?Y4R!%go13!#KN0!#InD8K!#Qg&|O2!#bd%!&aSjf0!&aR,!#6S&L!'cK$!&a<A1x!{0%!zL+O2!zW/!tU%!zW~!zWT!uT&HQ1EQ3E!t~$!&&Q%!%dA}!&\y'7!#_,K!%O\0!%OZ0!#9g~B!%OZ~!%OZI!#Id,!#I5a!#Z:$!#7i$8J!#I#p!#Y|D!#I#[8I!#Y|^!#YO<5MQ!#XP1!si:!$?lB!#V|$!#;C+!#I5~!#I5X!$/r-0!$/r/85Q8>Q!#I4$4p!#Vu/f?!#Vm&1CfA!sj$^!#=+%6!#=++O2!#Hm~!#Hm8!#4d'|O2!#Hl/|!t}$!#3^C!%=s0!#7H'Q!#3\~!#3\2O=Q3?!%=K%3A!#E{+O5ei2f5Csp_o!sP$f!sN&3K!sN+Q87!sO$g03:KS8Mfl!+AH%3Jfjf4O6Q3GQ3K!++6&eQ!sI$!#6U+{!sO%3!sO+!sA-!sU,!v>+V!sU%2!sU,!sA,!sU+!+<i4!s[$1!t[,!++B4eQ34Q8M!&5B-!%@5'5ufkf1f0O1!$V6%[!++V$!%@s/!++W2eOCi2g6Mmap_W!v\$gi2h!s6%!w>%hi2i!s6%S!s6$ii2j!s6%Z!s6$ji2k!s6%!'ip$ki2l5Moutc!s5$li2m3Mf!'HD$mi2n3Mzs!s3$ni2o4Mou!'j-$oi2p4Min!'jK$pi2q4Mwin!s4$qi2r6Mcode!s`%ri2s5Mwor!#3+$si2t5Mlen!sD%ti2u3Ms!tM%ui2v4Mrod!s4$vi2w3CS!#qL$wi2x5Csp4!'g4$xi2y3CP!u{%yi2z3CI!s3%zi2{3CI!v,%{i2|3CS!s@%|!s+$e!s+$_i2}3CZ!s?%}i2~3CZ!z~%~i303CZ!{?$30i313CZ!vj$31i323Cf!sZ$32i333Cf!t5$33i343Cf!sZ%4i353Cf!sZ%5i363Cf!wC$36i373Co!sg%7i383Co!sg%8i393Co!sg%9i3:3Co!sg%:i3;3Co!sg%;i3<7Cnofas!wN$3<i3=6Chook!vl$3=i3>5CTOT0!s5$>i3?6Cflush!s6$?i3@3CW!~'$3@i3A3CP!sP%Ai3B3CI!s3%Bi3C2C!tN%Ci3D3CZ!tu%Di3E3Cs!xd$3Ei3F4Cre!tX%Fi3G2E4pB013Gi3H2E3!s2$Hi3I2E2!s2$Ii3J2E1!s2$Ji3K4Hsc'!s4$Ki3L4Hput!s4$Li3M3Ho!sO%Mi3N3Ho0!s3$Ni3O2HM!s2$Oi3P2bs!s2$Pi3Q3off!s3$Qi3R1!sJ%Ri3S2s!t2%Si3T1r!s1$Ti3U1c!s1$U!}3$`o").
Qed.

  (* [comment removed for export] *)
  Lemma LMEM_store_out : forall s c r r' M val b,
    LMEM v (mkW s c r) M ->
    0 <= ir_put r < cv_NO v -> arr_len (ic_outbuf c) = cv_NO v ->
    ir_put r' = ir_put r + 1 -> Z_to_le_bytes 1 val = Z_to_le_bytes 1 b ->
    ir_out r' = ir_out r ->     (* [comment removed for export] *)
    LMEM v (mkW s (icset_outbuf c (arr_set (ic_outbuf c) (ir_put r) b)) r') (wbytes M (zw (cv_P0 v + ir_put r)) (Z_to_le_bytes 1 val)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflArmLib6p ()) [] "#-/up%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g01Gbg002]g01ICS10Q10g0000S11g000SS12g0011S13Q!s%1g001VS14O1O1S15O1S16O1S17!s7%8O1S19O1S1:g002;Q11Q12Q16!sE%;O1S1<pB1000g0046S1=Q1=g01J\S1>p,1vg01KjS1?f6f5f4O3f2O3g00<lS1@g006AS1Ag006]S1Bg01M@S1Cf5O1O2g00=GS1DQ!s7%g01NXS1Ep,1vO1O2!sG%cS1F!t@$3;WS1G!s1$2]PS1Hf7O1O2Q!sW+3Q!sP$Q1Cf6O1g007;S1IQ1Cf7!s5$95S1JQ!v$$2!sS$g004TS1KQ!u]%Lg03<jS1Mg00@hS1Ng00AGS1OO1f5O2Q1MQ1NQ!s5$4!sh&!t\%bTS1Pf8O1Q1Pf9O1O3g01\kp,1vp,1CO2g01^9g01<og01>1!t~%g01_:Q!w~$;:S1Q!wu$!wm&RO1S1SQ!t}&g01_]g01`9Q!s;,O2dO3O2!sD$2o!t:,S1TQ1@Q1AQ1IQ1Ig014<g015MS1U!tX$6^S1V!s0$81S1W!w4'!s[$DQ!s7'g008XS1X!t=$!tg,Y!s6$Q!s%1!sB&ZO1S1[O1S1\O1S1]O1S1^O2S1_O2!vJ'0>=S1`!t4+!st$7O1S1aO2S1bQ1BO3S1cO2S1dO2S1eg00;_!uT,!tt'Bg009mS1f!u53IQ!s:'!u0'!s%+!tn$gO1!t|%hO1S1iO2S1jQ!tp,Q1`!sg1!|:$kO2S1l!tk$O2S1m!v\$`\!te9OYS1n!te'S1o!th-n!th7Q!s/'!t`$p!tn%!tt'qO2S1r!to3!sn+!vT$s!vT&tO2S1u!tj$ah!tj9AfS!s=$!tj&w!tj-v!zT+ARS1x!vv,_O2S1y!yj'JQ!#3J$zQ!sJ/D!s4+Q1XQ!y<&!xt${O2S1|O2S1}O2S1~O2S20!tr$c5!tr9GIS21!tr+2!xH-!s='!~Q,!tm%!tj'B!s?0D!s4+Q1|O2O2S23O2S24!tL$dB!tL2A!tL$1R@S25!tL,6!tL-5!v@+eOS27!v@128g009SS29!sX$!wq$!sJ'!wf%2:!s='5!s=0;!tO&!ux&Q!t$/A!sj-!vv+!}'%RO1S2<O1S2=O1S2>O2S2?O2S2@!vm-!t:+!yU/!tN,aO2S2A!tV&BO2!vD%CO2S2D!vD$f\!vD9?dS2E!tu0!w1+J!{;'!~t%2FO!#7q%1gl!ss9i;S2G!w~/!s4'!uj-8O1S2HO2S2I!st&jJ!st2!sw+0PeS2J!sw0!s4&Q!sd%!sU2R2S2K!sU0K!sU5!sR&S?S2L!sR0L!sR0!tk&kZ!tk,g00\DS2Mg01l!#8b0n9S2N!#3u,i!s<$oG!uO-2N!~L-qO2g020U!uo/!xT$!}A,S2O!sZ$!~+&!s@-!#=Z&21c!sf5!x:+S2PQ2N!|x7S2Q!si+31!tq1!yh+!zz,g024?!ud/25NS2Rg01;hS2SQ2S!#8S,UO2S2TQ1VO2S2UQ1IQ1U!s4&V!v>04g026P!tK/RQ2UQ2V!vD04g027!#9'-2O!sO-!v944!uN+8n!s[/P!s[,!v-5!s[,:=!t^7!v154g02;L!sR1!uR-!u84<[!sR>!u;5g02=j!sX=!u86g02?9!sX>!u88@Hp!vv3!u/-!v|@AWp!v|3!sa/!tp6S2W!sd+Bf!ty2!sa/!ty8D5!sX2!tj3!v3:EDp!uY4!sa5!tA5!ty+FSp!y]4!t83!sg7S2X!sj+Gb!sj-1A!|;-!#8V,2=!#6b$YO2S2Z!|t$I1!s^2rQ2U!s@$JBp,1vQ1?f]f\f[O3fYfV!ug$KPS2[fYO1g02Lc!sL'^f]f\O3S2\fZfWO4g01OeS2]fZ!wB+g01Q5!yK,!#<#-^g01SMS2_g02N0S2`Q2\!sW$ThS2a!sN'!tM$OE!tA'_f^f]O3S2bf[fX!sC$PTS2cg00?`S2df[!#A}BRO1S2eO1S2f!#A{'2gO2S2h!vU$N!#I9&O1S2i!#DQ33Q2e!s\'j!s/'kg02QXS2l!#Lg$WDS2mQ2`Q2b!sH$2O7g02Rk!u;'`f_f^O3S2nf\fYO4Q2cQ2df\!u1C!s+$2FO1S2o!tG%!#D:,S2qO2S2rQ1YQ!u-81Q!#Bw$2s!sW't!s/'uQ!u1'X]S2v!u1$n!u1-T:!u1'af`f_O3S2wf]fZ!u1+]!u1E!w5,!tD'xO2S2yQ1z!w;&2iO1S2zO1S2{!sj-Q!s/0!#@_$|!sr3}!u8+Z6S2~!u8$w!u8-UJ!u8'bfaf`O3f^f[!yU$VXS30Q2:O1S31!uE&_!#A8,!#Mb$!y''!#BL+!t>'[PS32Q2`Q1?fcfbfaO3S33!tI'!}d+W!}+$Q33f_f\!vV+_!#3>,!t72!#3N+!t7%2X>S34g02YXS35Q!t1,g02Zm!uT'dfcfbO3S36f`f]!t6+`!#3e,!t63Cg02\;S37Q36O1!t?'Q1HQ35!s9&!t5&^!{$+efdfcO3S38faf^O4g0054S39p,1vfa!s_$8!#RD$2`8!s['ffefdO3fbf_O4g010>S3!yo$fbO2g02a!~D+gfffeO3S3;fcf`!t,$>]S3<Q2dfcQ1IQ2TQ1JQ2jO1S3=O2S3>!}o'!y`%{O1S3?O1S3@!y6$3AQ1PQ37Q3;!uF$5g02cl!t='hfgffO3fdfa!y%$e<S3Bfd!#=>$!u;$fA!sR'ifhfgO3fefbO4Q3Bfe!#?e/3g02gQ!sS'jfifhO3fffc!sS%f!#=Z/3g02ha!sS'kfjfiO3fgfd!sS%g!#9t53g02j1!sY'lfkfjO3fhfeO4Q31Q3Bf!#=,63!zE'3=gflg03?DS3C!xT%fl!xs$fkO1fgO4S3D!#FN%!#T=%C3S3Eg03@WS3FflQ3DO2S3GO1Q3Efl!#YK$!sT,DOS3HQ!sE%H!sE5HVS3I!sE&I!sE5J3S3J!sE&J!sE/g01V5S3KQ34!sE&4!sd03K!zn$!s@$D!sz1ElS3L!sA&L!tA5KQS3M!sE&M!sE5TMS3N!sE&N!sE5UgS3O!sE&O!sE'!sB&NAS3P!sB&P!sB%!#Iv&!s$/!su+Q3EQ3FfmQ!w`+m!w`%lO1fhO4S3QO2S3R!w@%m!tY0Q3HQ!s@%H!s@4I!s@&I!s@4J!s@&J!s@0!w+&!s@$4!s@31!t6'Q!sp0L!s<&L!t24M!s@&M!s@4N!s@&N!s@4O!s@&O!s@'!s=%P!s=&P!s=%!vi7>!|$'oQ3Ffn!vi,n!vi%mO1fiO4O2flO3g00WES3Sfkg00XHS3T!#VA0!sU$O2O1!#`f-jO2O3O3f0!w{0o!t8,o!sa%n!sR$4!se$3Efo!wu5Ffp!s\,p!s\%oO1fkO4S3UO2S3V!x?%p!x?5!s@$I!s@4J!s@&J!s@0!x?&!s@$4!s@31H!s@&U!x?3!s<$L!t24M!s@&M!s@4N!s@&N!s@4O!s@&O!s@'!x?+!s=$P!s=%!|&@!vO$q!vO,q!vO%pO1flO4S3WO2S3X!vO%q!vO5!s@$I!s@4J!s@&J!s@0!vO&!s@$4!s@31H!s@&W!vO3!s<$L!t24M!s@&M!s@4N!s@&N!s@4O!s@&O!s@'!vO+!s=$P!s=%!{f>sQ3Ffr!vM,r!vM%qO1fm!{f$pO3Q3SfoQ!{\5q!{\5n!{\3!wU$s!t-,s!sa%r!sR$!{\&!s<$!wO3Fft!s\,t!s\%sO1foO4S3YO2S3Z!wq%t!wq5!s@$J!s@0!wq&!s@$4!s@31H!s@&Y!wq3!s<$L!t24M!s@&M!s@4N!s@&N!s@4O!s@&O!s@'!wq+!s=$P!s=%!{@>!v3$u!v3,u!v3%tO1fpO4S3[O2S3\!v3%u!v35!s@$J!s@0!v3&!s@$4!s@31H!s@&[!v33!s<$L!t24M!s@&M!s@4N!s@&N!s@4O!s@&O!s@'!v3+!s=$P!s=%!z|<wQ3Ffv!v1,!zW&uO1fq!z|$t!z|%s!z|6u!z|5r!z|3!w9$w!t-,w!sa%v!sR$!z|&Ifw!w35Ffx!s\,x!s\%wO1fsO4S3]O2S3^!wU%x!wU5!s@$4!s@31H!s@&]!wU3!s<$L!sV0!wU&!s@$M!s@4N!s@&N!s@4O!s@&O!s@'!wU+!s=$P!s=%!z`<!uo$y!uo,y!uo%xO1ftO4S3_O2S3`!uo%y!uo5!s@$4!s@31H!s@&_!uo3!s<$L!sV0!uo&!s@$M!s@4N!s@&N!s@4O!s@&O!s@'!uo+!s=$P!s=%!zD:{Q3Ffz!um,z!um%yO1fu!zD$x!zD%w!zD6y!zD5v!zD3!vu${!t-,{!sa%z!sR$!zD&Jf{!vo5Ff|!s\,|!s\%{O1fwO4S3aO2S3b!w9%|!w95!s@$a!w93!s<$L!sV0!w9&!s@$M!s@4N!s@&N!s@4O!s@&O!s@'!w9+!s=$P!s=%!z$6!uS+}!uS,}!uS%|O1fxO4S3cO2S3d!uS%}!uS5!s@$c!uS3!s<$L!sV0!uS&!s@$M!s@4N!s@&N!s@4O!s@&O!s@'!uS+!s=$P!s=%!yd7p+01@Q3Ff~!uT,~!uT%}O1fy!yg$|!yg%{!yg6}!yg5z!yg/!v\'!t6&!t1&!s4$!sg%~!sX$!ym&4!s?&!v_3!se$A!se0A!se$!sV&f{O4S3eO2S3fO1Q3e!w23!s<$L!s^&!w53!sC$M!sC7N!sC&N!sC7O!sC&O!sC-!w>+!s@$P!s@+!yl7!uO+B!uO0B!uO+AO1f|O4S3gO2S3hO1Q3g!uO3h!uO+B!uO5h!uO+B!uO5h!uO+B!uO5h!uO+B!uO2h!uO+B!uO/!yh1D!uP&C!uP0C!uP+BO1f}O4O2!u]%3Q3Sp!y7%!yw3!t7'!yz2~!yz2!vj+D!t@0D!sj+C!s[$4S3i!z$%i!vg3!sd$E!sd0E!sd+DO1!tn$O4O2S3j!w:+E!w:5j!w:+E!w:5j!w:+E!w:5j!w:+E!w:2j!w:+E!w:1!u74F!u70F!u7+E!u7%A!u7%k!u7+F!u75k!u7+F!u75k!u7+F!u75k!u7+F!u72k!u7+F!u7,!yI1!x/'G!u80G!u8+F!u8%B!yL'E!yL+D!yL9F!yL4p!xv$!#;41!vX'H!tF0H!sm+G!s^'!#4Q%L!sE&!vU3!sk$I!sk0I!sk+H!sk%D!wE%l!w$+I!w$5l!w$+I!w$5l!w$+I!w$2l!w$+I!w$,g00]DS3m!#q:,aO2S3n!$,K&!$5Z,!s7%!sE$o!s4'b!#|k&!s+%S3pg00[\S3qQ1YQ1^O2S3r!#|x&YO2S3s!sa'^O!#}9'_!sl'S3t!s/'u!sN'!s\$vQ2Mg00\`S3w!t$%f1O3pB0000i202HapB0120S3xQ!sS$!sd'_O2S3y!tr+!sI$zQ!tm%2!t%${Q!tb+2Y!tb+2Z!tb,|!s/'}!t&&!tR%2Y!tR,!tL'~!tL02ZO2S40!tL041!tL'HO2S42!tL-H!tL,I!tL+4!#d1%S44!tL1H!tL445!tL1IO2S46!tL17!tL&1{O2S48!tL,1{!wV,|!tL,9!s/':!tL01{!tL5;!w@1|O2S4<!tL1=Q3m!$7I14>!sW'!$8g'Q!yv,s!yv24?!sh$!#i-'kO2S4!$58'f!zk3k!s1,l!sp3Af~!uF$vf4f0f1O2i211!y]%1S4BQ3vQ!u5$!s5$Cf5g00^5S4Dg00^Og00_5!z]'O2Q3seS4EO1S4FQ49p+01B!t'&9!t'%!s~'G!s~$6!s~'Hf:Q!s^%IQ43p+01E!s^&>!s^1J!s^$0!s^'Kf?!s^&LQ3|!#4L$!s^%C!s^1MQ3vQ!{g$!s5$NfD!s^&OQ3tp-0!s%%Q1=!s%/g01D5S4Pg00`6S4Qg01DUS4Rg01EAS4S!sI%EjS4TQ1=Q2iO2S4UQ!s?$Q!s:%!#z%&2S4V!s9'OO2S4WO3S4XO3g01FSS4YO2g00_VS4ZQ4Q!#4a$K!s0$g00n^S4[!#hb$`bS4\Q1=f2O2S4]f1Q!s@$!s+'!sA$4O2S4^!wp$o<S4_Q1=O1O4S4`f5!sO05O2S4af3Q!sJ-bO4O4g00a@S4c!s<$g00a^S4dg00bBS4e!s;'bmS4fg00cLS4gQ4gg00clS4hg00dLS4iQ!sQ&Q4fQ!sG$Q!sB$e0S4j!sB;TS4k!u_%f?S4!#tu$BO2S4mg00fbS4ng00gIS4o!w7$<!$#E$0glS4pO7S4qg00hLS4r!t/7f7O6S4sO7g00i0S4tQ4gO1Q4d!sS7Q!u79Q!u29Q!u,$Q4mQ4nQ!tk&sO2S4uO4Q!ti%vQ!td:8O6S4wO7Q!t_ug00j9S4x!tj$!s+%!vr%!$#B4!s%8!$$D'Q!$$D$4y!#}M0!s$5S4zO2S4{!t7-pO1S4|O2S4}O3!tO9!$%D$!sh'~O2S50O3S51g00iRS52!vr&1ZO2!vo'53!vo;9O6S54!voxQ4mQ!t\,!$Lb%2S55!td+6!sfA55!y8,14O2S57!sa+8!u%/!y}E!s`-9O8!s$%g00j\!s`,hO2S5:g00k>f0f2Q4Dg00l0S5;g00lPS5<O2Q1FQ!s6$m0f0f2O2Q5<O3dg00m\!}6%f1O3O4S5=i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!#78$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__p!sl%:i2;4__p!sl%;i2<4__p!sl%<!#7m:Q1!$Fi%f!w7$>!$TX$@Q5>f7O!$CA'IQ1IQ4zQ4|O2Q!zB%?!sW%@f9!sM,!sk&AQ1Df4f3O!vO$>!#<A-!s+2125!s+$!#;2$7!s+$8!s+$9!s+$:!s+$;!s+$<f0Q1dQ1mQ1u!#>^,!#=}'W!#I-/aO!$#>+p+01Sp+01Tp+01Up+01[O<i2=7__arith!wY$=i2>7__sat57!s7$>i2?!s7&6!s7$?i2@2z!sT%@i2A!sC&5!s7$Ai2B!s7&4!s7$B!sN'C!s=&3!s7$Ci2D!s7&2!s7$D!sN'E!s=&1!s7$Ei2F!s7&0!s7$F!sN'G!s=%48!s7$Gi2H!s7&9!s7$H!sT-E!t0-C!td-A!s+$?!s+$>i2I!t7&!sx%IQ2Pfpf0O1Q2Qflf1O1Q2RQ!$EK14|O2S5B!x|$!y4$|!y/&C!$>U6fff2O1Q2Wfcf3O1Q2Xg02kA!#Nx,P!#Lk%O!#Lk/O!x?+N!x6%JO4S5DO2S5Ep+01MO3S5F!#O%%L!#O%8N!#45$GO1S5H!#O/1KO2S5IO3S5Jg02noS5KQ1L!sK2JO2S5LQ1LQ2[!t9&M!t99!#@\$5MO1S5Nf0O3S5OO1i2J1l!}=$JQ1:!|;%g02lOg01<ES5PQ19f0O2S5Q!#H-$5Qg02m_!|N%KQ1<!u=$!wO$1<Q1FQ1<f0Q4tQ1;O1O3i2K1o!t-$Kfcf1f0O2!tu&N!tu9P!tu%RO1S5S!uc2LO2S5Tf!$CQ$oM!sl%5RQ5Tf1Q3nQ3pQ3rQ3uQ3xQ3zQ3{Q3}Q3~Q41Q42Q44Q45Q47Q48Q4:Q4;Q4=Q4>Q4?Q4@Q4Ap+01FQ2MQ4BQ4CQ!#G0'I!s:$GQ4HQ!#Fd'L!s:$JQ4KQ!#F@'O!s:$MQ4NQ!#Et0!#5384PQ4QQ4R!#EM/3?O2S5UQ4XO3S5VQ4YO2Q!#E1'S5W!#E4&!#Dm0!#DJ,3O2S5Xf5Q4aO4S5Yf2Q4`O4f1!#D[+Q!#DO%!#<NQ59Q4s!#=4{!#B^+o!#>j,ZQ!#B@y!tA1eO2S5[!tD+\Q!#?mz51!#?m,6!u_-]!#AK::O6S5^!t\\56!t#;;O6S5_!#@IM52!#Eb%57Q55O3S5`!u5+a!#@W&O8Q5:Q5=pB212!#9;$!#9R$!#>b$!#>Z$6!#>|$!#>t$!#>l$!#>d$!#>\$!#>T$i2L4__p!s^%Li2M4__p!sf%MS5b!|lB!#>y'0O2S5c!#>y&!s:%5O2S5d!#?'&5d!#>f,5?!sD%ef;!#>z-!s:$ff=!#T>+If5f6O2S5gO2S5h!#?/=!#?5U!s+$L!s+$MS5if0!u/$Cp+01hO!$dR0!#?\&24!#?_Dh!$Rv,p+01Xp+01Zp+01[p+01\p+01bO!#<i$!x0%>!#<{,@!#=5,B!s8-!#=S$D!s8-!#=q$F!s8-G!s+$!#>=S!s+$I!#8%~!#8%g!z>7=Q!#7S@^f6!#7X%!y\$jO4f2!sB'af6!#U1,5kO4f1Q5X!#7`[4w!#5yX!~L'!#4^%Q!#MM'lO3S5mQ4ng00n;S5nQ!#QY+YO2S5oQ12Q1]!#:S$p!#3,%Q54O7!#4x\ZQ5^O7S5q!sg[\Q5_O7S5r!sg[!#7K;<O6S5!#;b]!s|9=O6S5t!#QNF5l!#70'u!#7xK!xL%`!#U0,!xL&vO3S5wQ52Q!xG%5oQ19O3S5x!t4&!#8;bi2N4__x!s@%N!#8I4!#8A$!#89$i2O4__p!sR%OS5y!}2H1@f!$r=+!#R}%1_O2f7!#s]'DQ1B!}2%zf9O2S5{Q1@Q5zf;O2S5|!#8^+!sJ$}f=O2S5~Q1@f?Q1D!#8L%60!#8`%IQ5g!vb,!#iw,!#8a]N!#8g@!s+$OS61f0!#:3&!#84&O2S6!#8j-3Q22!#8m?E!#8vU!#7P$!#8v~!#8vR!wO&Rg007XS63g0088S64Q1;Q5TO2!v7%5!wd$eS66!#9I/!#91-!ya/!#Hv8@O2S67!s:02{O2S68!s:'UQ4WO3S69O3O3!#I?%!sq15!#hA&!s[,!so%zO2S6:Q4VO3S6;!sf-!#J#&!#h4+!#9K22!#9/,6<!#9,%S6=!#90Z!#3H?!#brI8!#bQ96>O2S6?Q52!#4o+!#5DAlQ4n!tF7!#cw,!$bU+!#c%$p!tL9!tP%@!#HQ'!#7cCg00oZS6A!vFV!#<615O2S6BO3S6CQ52Q6?!urH4{!vG$7!t~K!#J0>!#9HD6B!t6+S6D!t9'g030YS6E!yYl5`!xl0S6F!xoG5w!tk+O6!#:#XQ!#8|0Q1AQ6>!#8u$Df2Q!y/$2Q29!#3Z$f1f4O2S6GQ6>!#8?$4zf1!#9A'AQ1Bf3!sb%3f5!s>/If3!sa%H!#KI$Df5Q1IQ6H!#8{+!$$V$1B_S6I!#8|Rf0!#7b+!#ZJ$6O2!#7l%U!#7l,f5f:p+01OO!#av$=i2P6__sat!#``$Pi2Q!s6%!v\%Qi2R!s6%!vf%Ri2S!s6%!#aw$SQ30!#;h&R!tH&1O2S6J!u[$Q6JQ6!u~$O1eO7O6i2T2Hx!wA$Ti2U1!s1%U!#]K+LQ5HQ5LO3S6KO1eQ5Ip+01EO6Q2[Q5J!s9$KQ1LQ!#^'%]Q5O!#:p+2^Q2_p+01QQ!$t/-!t3$Jg03B5Q2d!t5%!$u6+3CFg03DU!sa&P!sa-S6LQ2^!#}i+3g03EbS6MQ5GQ5Lf`g03Fo!#K^hD!#K^5G!#K^5J!#K^5M!#K^4Q1=!#8v&!#8r+\Q1=!wf%N!#[C]!#E|83O6S6OO7S6P!#VIN!#ol+6Q!}uH:S6R!#Cs&@Q5c!uF%S!}4&!s3$T!|;4:S6Uf0!#k\-p+01XO3S6V!{o%!#?#,!#RE~!#RE~!#RE/!yer!yh:!y^\6O!#QAa!#>:$qO2O3S6WQ4nQ!#Pn+!z`:4O6S6X!#:i$Y!zbI6W!zb$!#L_+!z_G!#L1%!#KZ+@f1!#KK,!u+$S6Z!#KO$2O2O2S6[!#9W&!sD$!#JV0!{'+!#Ix$f0Q1tQ1o!{124S6\!tZ$!#HX~!#HXX!#7F'6MO2S6]!#HG$!{N~!{NZQ5bQ!#_L0f!#_L/S6^!#_OPf!#MW1Vp!#M\&Yp!#Ma&`!#_O~!#_OXS6_!wc~!wc\yQ!#RB3f!#d'1!#R?Q!wfI!#R?~!#R?WS6`!#RB&GQ63Q!#R8%LO2O1S6aO2S6b!#R;&c!#R;;!wr$!#Y,2!#QQ469!#Qm<6;!#QI>!#P|D!#M\V!#79%5!#MCH!#8~$5Q!#M~$d!#?X1eO7S6f!#MWZ!#AA;6O6S6g!$4/~!#S-O!#O&'S6hO7S6i!tf+!wF]!vw+5lO3S6j!wTN6jQ5vO3S6k!wT2l!#b0&!#b+W:!{13!#Ns$6Zf!$G/&If1f3O2S6mf0O2S6nO2S6!%Yr'!#Dj%p!$2|'!$2A%5!#Oh03!#=7$1I!sA%S6q!#a0'6q!#O3+!$2x$!#`}Q:!#Ey%!#4S0T!#4S,!#52'f7p+01Fp+01NO!$/:$!vO%P!s+$Q!s+$R!s+$Si2V!#Nr$!$1|$V!uC'rQ5G!u3%6b!$K=,S6rO2e!v]']!sK%!s:$O?Q2]Q6K!#N//6LO4!#Nf/]Q5J!#NQ1Q2`Q5FO1S6s!#NW/!#O31cQ2dQ5OQ!%Bg$2iQ2k!%:&%2mp+01QO!%<A%!#O5%1=S6t!#O8'!s\;PO1O2!#No%!#:v~!#:vZ!#Nd3!#`G$!#6:+!~@@o!|S$o!}6'!|H:!x^$YQ1YO2f0!yD-!#DT~!#DTO63Q2iO1!tp$eS6u!#SZ~!#SZo!#LpD!#RnP!#LP12g!#LP$v!#KHP!tz%!#Rt&!#Jw$2gO2S6w!#Jw6Q!#Rd~!#Rd~!#Rd~!#Rdn!#P~J!#;h%vg032MS6!xz%o!xz'k!$ei$S6y!#QLe!#Q%&Q6wg0330S6zQ1Y!t3$S6{!#Q:AQ!#Pz~!#PzY6_Q6cQ3m!%i316|Q26!$_1+2A!$^?16}!z%B!$c,%>O2S6~!$c,,>O!$c,'?!sz270!$c&0>!$a\371!$c&0!sh/!sF$2!{IH!#{DA!#td:AO2S73!#IQ<73!#IQ8S74!$-J>!$>},7O2S75f7!#t5,76f4!s5,!#tP-!$]\2a!s^17f3!s@&5j!s@18O4O4S79!}5Df!#HY|!#r'%7!$<s+7:Q54O7S7;!#Jx\5^O7S7<!u,[q!$-a$7=!unw!$?c%!$]q'7>Q5sO7S7?!t<C!#KAbyQ52Q!#K3I!#J}$!#<#+!$-+,!$?C_Ni2W4__x!s@%W!#6[/B!$-4,!}QD!#KA%AQ1B!|=%@f8O2S7A!#KX+2O2S7Bf:O2S7C!s=,!sM$Df<O2S7E!$,w+!s=$Ff>O2S7GQ1@Q7@Q1Df7!s?%HO2S7I!#L7'Q1If6!#>R$7JQ6{!#LB$!sR&K!#LB'7K!$20,7LQ7J!#LF;!#LXN!$-W-W!#9O-!s+$!$-]%!$X[-2D!#7},!#ZuB]!#MH7@p+01Lp+01Op+01Pp+01Qp+01WOAS7M!xo$=!#9~di2X!$Vi%!$WR$Xi2Y!s7%6!#HH$Yi2Z!s7&!#vs$Z!w[,2h!wQ%!#NW,2hO2O2eO@!#Mz-!#M@$J!#Lb7Q6s!#M>$!#Mt:!%gH&!%ft&Q2vp!#Mt2Q!#Mo-!sW:!#Mo-^Q!#I&~!#I&~!#I&u!#nT$7N!#I&eqO2S7O!#I&~!#I&~!#I&~!#I&~!#I&U7NQ!#H}2u!#H}%7P!#H}n7OQ!#Hx%uO2S7Q!#Hx~!#Hx~Q6|Q!#HJC6~Q70Q71Q!#G6j!#F?,!#Def!#CiD!#CJD!#C'D!#B7~!{%$!z`%!#B7O!#54+!#B7k!s+$!#B/`7AQ7CQ7EQ7GQ!#@{4qO2S7RQ!|B$!#@r&7LQ7R!#@b~!#@b0Q!#?Ol!s+$X!s+$Y!s+$!#?--r!u\%!#?--r!#?->!#=y5!#?-CyQ1zQ2{Q!%|j&Q2~!#?-@!sW:!#?--]!#ew~!#ew~!#ew:!$-#%zO2S7S!|G$S!#f&Fz!sY$!#f&~!#f&`{O1!tp$e!#C{~!#C{~!#C{sx!#C{$T!#C{exO2S7U!#C{~!#C{~!#C{~!#C{~!#C{VT!#C{%7S!xu'}!#C{&V!#C{oUQ6zQ1z!t-$S7W!#C{~!#C{~!#C{~!#C{~!#C{~!#C{~!#C{?V!#C{TT!#C{~!#C{xxO2S7XQ!|B$!#C{-X!#C{~!#C{~!#C{<y!u\%!#C{-y!#C{>!#Bn5!#C{9!&@g&!%0B'5Sf1O3S7Y!&@wJQ32p+01R!#DK&!vx%012JQ31!#DT+M!svRQ!#Dj$MQ5If]f0O!%16iE!#:,5H!#:,5K!#:,5N!#Dno5vQ52Q5v!#DcF!vO'!$3K'!#Dm5S7Z!s/$!#Dp~!#DpF!%R7&1S7[!#h1-\e!#8ryQ1!$Q5nQQ6O!$=7,!$VzK7]!#4x&!#li&0O2S7^f1O2Q!$Vw77_f0!#iu-!|4$O!t&%!#3Wx!#=:{!#7Y%!{v4!#xD$]!%8j-S7`!wa[X!$ghZ!$UZF5O6S7a!$jU0!#DVD57!#aS&vQ55!#DN$b!#DNT6!#;m-S7c!#;^0@f2!$U|,!$@D$_!$?0&!#8q$f1Q6z!||'!#sd$dO2S7e!#D|86!#:o-S7ff0Q2CQ26!#71,!zS0!$>^$!zSy!#7}~!#7}X!$UC3gO!%5i\g!$PX1Wp!$PS/[p+01a!$U@~!$U@Y7g!w`~!w`\!$U@5gO!$U@_!wfI!v@%!#ZM~!#ZMU1IQ5M!$U=,I!%$O%7h!$U:%7i!#NU~0!#I:D1!$3n9!&Z&$3AO1S7jO1S7kO2S7l!$3b-!$3~1l!$4B<!sy%7jO2S7m!$4i=m!$4i:n!%%f<!s+%!#:Z$f4Q75!%<4,5jf8!$5'%8O2S7oO4!$4`$bO!%<6C!${h:!#:g?5g033MS7pQ4m!$0q'qO6S7!%9gC!%#|]l!$4w&RO2S7sO3Q!$TK/7tQ6F!$Wx[6Q!$5A;^!u'<!sW97!$51$!#>b;!$7nX4n!$\@,!%<p$!$7A<tO7!s$'!v-Z!t]F!wT&g!$9M,u!#@c:>O6S7v!%+8\Z!t#;?O6S7!%S?y!$9<$!%S4+7x!tT;@O6S7y!$_5~!$^`'!#Y;ABQ4nQ7s!#Y;'!#Z^`b!#hU,l!$c$$7z!tWH!#cD%zQ5v!}_2O7O8S7{!#Z|pi2[4__x!s@%[!#FC-!s+$!%BF/!s+$Oi2\4__p!sx%\!#9AP1FQ1=f!'4i$Q!%/1&S7|!$_j,f5O2f1O2S7}!#G?&f2!#GQ$S7~O!%0\,!%0Q$f:Q!'63,f3!t&$f!'5l1f3O2f<O2S80Q1@Q7Bf=O!&?30!sL$:O2S81f?!s:%81fAO!%UK,:O2fC!tO/9O2Q1Df9f:!$a~07!#I@-8!t1%I!sM%S8!#Ig'Q82!#Ue,7!#^1M!#^7T[!#JL-!s+$!%DU5!s+$\!$=0/BQ2@Q2;Q28!#BnM^!$=9-!#KU3f?!$=D$Mp!$=?/Rp+01XO!#A|$!#_s~1!'<y+!wm-!'4%,O2Q5M!#bj%h!'$c,O2eO@i2]3Hwn!{b$]!#`G,!#_k1MQ5NQ5TO3S83!#^tM!&y`$!v2$!%me%P!%me/PO!%kp,p+01KO4S84O2S85p+01NO!&z:1eQ5K!&J\$!s[&Q3K!tw&83!&z=Jf0O2S86!#~u%1!$#X8!srJ!tX&PO!$fl05>!'D0,BO2g035^S87!&=2%!sB/3S88Q30Q88O1S89O2Q87Q88Q89!#d53!wH$!thR!$%X%f0Q88!u`$=Q1BQ1=!t'0P!%nV8!#do$!&Ac2N!'OS$!tT:f0!tM0S!tM%i2^1z!v<$^g036>!tI,O!tI9!u,$S8:!tL4MO2S8;O3S8<!v$=!tP/!u;$S8=O6!v?+f0O6i2_2E!#g<$_f0O1Q89!#g@+!xmG8=Q8:Q8;f^!#QLhG!#QL5J!#QL5M!#QL5PQ2MQ!#eC~!#eCG7\e!v%~!v%O!#TO-6RQ6Uf0Q20!xC+p+01Z!#c]/!$$l~!$$l~!$$l5!v[p7cQ7ff0Q1~Q1w!#4e,!vg0!#_q-!vg~!vg~!vg~!vg&!#`O3iO!#`O\i!#[g1Yp!%]=/]p+01c!%o:~!%o:~!%o:B!w]q!#`L5i!#`L`!wcI!#`L~!#`L^8:!#`L+8;!#`L%8>!%@T%!#`I~!#`IG1=Q7n!$lEI9O2f9!$l#,!#^j49Q!#^`O!#]j[6FQ7t!#Uj[7:Q!&$B0!#Y#Ps!s@<t!#W+W!$DH$!#\p+7v!#\M_7uQ!#ZT]5ZQ!#Yd]!#Ze<AO6!s|-!#WJ0!$3Jk[i2`4__x!s@%`!s+$!#WRA!s+$\!|BU|Q29Q7~Q7}!#UF-:O2S8?!#VZ%f=Q1@f>!sD'zf4O2f?!#VP2;O2S8@!#VF&8@!#V?,5!sp$fE!sA&?Q1Df:f;!#VI08!#VI-9!#VI&!sM$S8A!#VI+A!#VI,8!#VIS!#VOZ`!#VUX1}Q1yQ1w!$lh0!#9$K`!#V^-!#BB3f?fxp!$lw&!#VY+!&G#+ZO!#8A$!#Vc~!'ox,!#Vc-!'d}+O2Q8:!x,%8>!sR+!#Vc%!zt$_f0O1i2a1si2b1ei2c1nn200112a00021112b1112ci2d2s!$2m$d!#W9-4Q5EO1f>!$8f-!#RkLQ35!%=-$8!&s@$7!#VJ&5D!#VC/!wP,!sx3!ws$NO1Q!#V:1=!v=$!sD+!zw+Q!#Sl'!s}>!#S6'!#XE$C!t$&^!$Wn9!tk<I!#Y?+!tP-!sv+Jg03HEQ2dQ6K!uYG!tb%5DO2S8D!uY$@Q7^Q1Df0!t7,!#\J$!ux$!sV%!#Zt$QO1f1O3S8E!w@$<!ux$<!#U;/7dO2!ux,O!#62$^g00YhS8F!#T4%N!sY0!#3>,!tG$S8G!u-+8E!&FQ%\!&GU&!#E@f!&FW~!&FW@!%{l/WO3O3S8H!#xu1!$4A7!#@h$Yf5Q4`O4O!&F5[6!&F5^59Q4wO7S8I!#sy~!s2$y!#sy+8J!&EX_qQ!&D`]7>Q!&DER7b!$6L'!#?=e!#>u<!#>cA@Q6T!%Ol&6pf7O2S8KQ5{Q5|Q5~!#M-&If5!}6/6!#>T$!#<oc!#<W;!#kz/4Q1Df!#55&h!#6W$!#<J;f!#38+fHp!&1>5!&C1~!&C1~!&C1~!&C1D!#E6;!#4g167Q5V!$-P3!#4Y16<!%;K675O4f3Q!%;-$!#4fZ4Q!&=c0!sdQ^!#4?W6C!$Bl05_!#L}]8JQ!&AK^qQ5!#Pw]>Q!$&x]7wQ6h!#5ZK!#~S$b!%^\$8L!$E61O!$ZM~!$ZM&B!#Mm^@f7Q1D!#}a$S8M!#MX$!#}M$DQ6G!$FL$!#|5$!%:U$7Df>!#6e$7Ff!+3Z$fBQ7H!#La'1If6!#6c-!&BT%!#CQ'!&AUG!#LgT!#L[J!&AR5AQ1BfIO2S8N!#L\Mh!#7KEp+01bO!#6<$!#^b~!#^bYGQ7[O2S8O!%x'n!#7gzQ!#7[F8H!#7[B!s+/5Xf6Q4a!&T,-^!&T,-!%LT-!$?O%6!s6D5jO4!s$%!#8KY!#BSE!$9_%\O2S8P!$4+G8P!$;v/!#5tD!#Fs[5Z!#F>^5\!#F>^5]!#F>0!&bzi!&Q]<!#6_A@Q5f!&P?$!#VY%!#Ei,!&ane!&P3;!#EN0fI!#qAD!&O]-!#EG~!#EGo66!#4a~!#4a^!xr,!$__=!&`d]7a!#DO0!$@ZV!#@<%!$Kv&Q6g!$^QO7!{{0!{i3@f3Q8M!#d`,Q7e!#>C,6mO2f5!$^=;7!{?/!#u,%I!$0+5!#M\%!#]?+!#Y^8!+HQ%Q8N!#=R9O!'&#$!{B~!{BT!vV%8OQ5R!#B9$65Q8G!#bg$!#]=&!$99-Q!v3+P!#wV$LO4f!&F<$IN!sM:f!sO%!|S~!|S]!|M:!$hq^!'6k/!$U=W7Q7p!#<3,6!$ghO!$g\1D!#`q$O!+T0%f1f2!$Gb,!|#::f0Q8N!#VD-fHO!&NU$!z{~!z{SO6O6i2e2Hi!uq$ei2f1!s1%f!#g%%!#f;H8DO7!&>q~!&>qZ7]Q7_f0Q6^!t{&f!}%%`!$6J~!$6JY5KQ1=!uP%!#i;'!$FJ-IO3S8Q!#689!#jA1!#i_3!#mM&!#mJ+!#jF'!sy0f0!sd,p+01K!#jH+3Jk!%EC'5G!sK/JQ6_Q!&;<-7[!#PM%eO7!ts5NO1O2g03L9!s7-1O6!#lq'!s=-3g03LZ!#5l+!z50!tJ%!z4~!z4Y!#LwLg0344!s-&]!'Qf$A4!#<h':O3Q4X!#M=C!#kM,k!%r&-!%rm,!#LR^q!'1S_v!#K%_3!#K%H!#8X?5Q7p!&=$-!tXX6Q!#9fC!&x/-!t6/!sw`!#Ol+!#M5{!#M+Ad!&c2$!s0$8!s0&ef:!#;S'4f5!'f\$!&=$&6!#4/$@Q5fQ60!#kze!#MR5f!'HWI!#[N'GQ!#3H'!$uA%!#8\-!&Jr1_p+01`O!#7>$!#=C~!#=CR5O6O:!$$-,!u;%M!u;%FO6Q1H!$$?$:!%:#/!#=U<Q37!$$0%RO!+Pg,!$$>/!%:D+9p,1vQ5OQ85O!'O;$Jg03N6Q6Kp+01OQ5Dg037Fp!%rh'!%Vu%Y!%Eu~!%EuM!#\F476f4Q5jO4S8S!&%j7!&%U$!#6F+!$tBC!&t$_!wG%iO2S8TO3S8U!$:W06e!#4oD!%GeD!'0i\9!$=mG!%H%~!#Rm$U!%H%0!&Ka+!#l0~!%GWH!$9,'0!x6$!%9o$nO2Q!&#_-7O2S8V!$:k$WQ80!%H%1f6!sb$!%Gv,!#6S$!#6HC!#6NN!%~VTn!#6]<Cp!%~V3!#73%fzp!%~V<!w]$!$8S~1j!&M[/!tb&!#TI$8O4!$7Q-!#53%JQ8BO3!#5O1!+e5$5OO2!#5L'8gp!#G/&5LfX!#57~!#57B!%+K:7kO1O2S8X!&[X,8!',}'S8Y!s`&!s/>!s{+!sk+67Q6:!sk-Z!sY'Z!sY?4V!'0,;!sM0U!'/l7!s$/!#7r78Sf2Q77!'Aw'S8[!#7N{g01G?S8\!tF$!s+$5lQ4}O3S8]Q50O3S8^!#7x%4}!s7&_!$y=1!#}tC52Q8^!#loK!#8Af!'Ae[!#FD@!%#l$!#HK'!$#OF!'-F+!wkX!'@a$8]!#8k'!sjWl!u,$`!sjCi!yZZQ8]!%cW&HO2!y3&`!y3H!uU%!sl21JQ2tO1S8`O2O3!yN,!u-}3=O2S8a!u1h!'7h%!+s:%S8b!u;1!t|`8T!tqn13Q1[!'9L'8c!tv0!s$+!#?o~!#?oU!'jT$f2!'pH,8dQ5CO2f!'FT'f0f3O2Q8d!$+l$AQ8WQ1@Q8V!%'7$eQ1@Q5}!$+|&!$&d$6O2Q1Df6!%&<%!%aM/!#@o$f!#l]+S8gQ2Sf8!'kz$8h!sW'f8Q8f!s3&!'6H%Q8h!+3&$!s?$1AQ8g!s<&!{D$2!sT53=!sT8bO!$U_+!sQ'1i!sQ8cO2!s$/!#BF~!#BFNf!#BF3W!#BO;fA!#BF~!#BFB6bQ5B!xt,!tu'5G!wt25!+8N%!#Bs-!s<$!xJ85B!#3n%i!sW6!xM45B!xM%!sQ5!xM2eg011NQ5GQ6a!#c$$!#D5,!#Cq%JO2!#D21<!$R-%3>Q3AQ!v~%NO1!#dM%J!#e6&!s>'Q!#e6-!sZ$!#eb,1TQ1eQ!$PD'MQ8i!s{,OO1!%eH%X!#cah!%Ocn!#3u%!%`xk!#>|F!%Fd'8j!%aM0!#8Q@!&#,,!#C-%7!#C-%kQ8aO3S8!#`<'!&#3N!$ap'0!#OD%1!$K7%Q2Sf!'z3$!zt&m!%y86!~T&!|0&p+01[!$}m~!$}m~!$}mB!z6r!z9s!':BY!#eo%!$Gb'!'9i$!zRJ!zL%l!#??&kO2O3S8nQ5!'9|mf0!'9q,!#;A&m!+DT$!'9oBc!{B%!z^+O2!zi2!#z_~!#z_W!uW'iQ63Q3A!#?S$o!$@t%7gQ!%Yt~!%Yt$Q!#B]7!#bT,!#QC}!#50%8k!#Pw%pQ!#Pz'!'0PH!'0B$8p!#Pz~!#Pzl8j!#PPH!#b=a!}F$!&'@O!#9A+!#Iv~!#Iv^0!#Iv-q!#Iv$!#:\%6mQ8qO!#Ip+!#If%@f>O2!&'x1Q2Sf6!#;&-r!#3^$!&+$,8r!#Gi~!#GidCp!%LN2!$_o'Bp!%LC;!#Gi~!#Gi$8o!%Kz-8iO!$8N%!#Ds0!#DR+O5ei2g5Csp_o!so$g!sB&!#rm%DO6!#FV-!#F=$J!sl+Q8R!sj$!#Fc0BQ5O!,AM&!z#$Jg03:KS8sp!$7v$UQ2V!'Zb$fV!t/1BQ5J!sa'!s|7!wQ,i!t&'Q!s}'!sB-!t'&U!t'6!sh0!t18!xe+q!t15!sB,!t1&T!t17!sh/!v:81!yg2!t74!sH4!t=&S!vM7!st5!&2733BQ!&1}-!,Cz2!tL&31!tO&M!sQ5!$2[$fSf0O1O!#3v$!%RV13BQ!%RC-!t23eOCi2h3CPW!z#$hi2i3CS!':%$ii2j3Cf!s3%ji2k3Co!s3%ki2l3HNO!s3$li2m2_H!tK$mi2n2F!#5I$n!$;a$n20110!s#$12!s/&i2o1!sW%oi2p2F!u0%p!sW=!sR'q2F!#6Z$q!sREr2F!#74$r!sREs2F!x[%s!sREt2F!#mB$t!sREu2F!+Lm$u!sR?2!sR$v6Mmap_!wO%vi2w!s6%!w8%wi2x!s6%S!s6$xi2y!s6%!%M>$yi2z!s6%!+OJ$zi2{5Moutc!s5${i2|3Mfr!s3$|i2}3Mzs!s3$}i2~4Mou!+O`$~i304MinppB2130i314Mwin!s4$1i326Mcode!s`$32i335Mwork!s5$3i345Mlen!sD%4i353Ms!tM$35i364Mrod!s4$6i373CSb!s3$7i385Csp47!s5$!'AG$hi393CI!v%$39i3:3CI!u~$3:i3;3CS!s@%;!sS$ii3<3CSI!s9$<i3=3CZ!sF%=i3>3CZ!ze$3>i3?3CZ!sM%?i3@3CZ!vj$3@i3A3Cf!sZ%!#7~$ji3B3Cf!sS%Bi3C3Cf!sS%Ci3D3Cf!w<$3Di3E3Co!s`%!#8x$ki3F3Co!s`%Fi3G3Co!s`%Gi3H3Co!s`%Hi3I7Cnofas!w@$3Ii3J6Chook!v^%Ji3K5CTOT!y6$3Ki3L6Cflush!s6$Li3M3CWB!s3$Mi3N3CP!sP%Ni3O3CI!s3%Oi3P2C!tN%Pi3Q3CZ!vf%Qi3R3Cs!xV%Ri3S4Cre!tX%Si3T5Hout'pB013Ti3U3Hvb!s3$Ui3V5Hp!sB'Vi3W4Hlen!s4$Wi3X4Hput!s4$Xi3Y2HM!s2$Yi3Z1!sh%Zi3[3val!s3$[i3\1!sI%\i3]2r!s}%]i3^1r!s1$^i3_1c!s1$_!|W$ao").
Qed.

  (* [comment removed for export] *)
  Lemma LMEM_store_msg : forall s c r M m,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    LMEM v (mkW s (icset_msg c m) r) (wbytes M (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 (msg6p_addr m))).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflArmLib6p ()) [] "#0HHp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g01Gbg002]g01ICg0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15!sY%;O1S1<pB1000g0046S1=g01J\S1>p,1vg01KjS1?f4f3f2O3f1O3g00<lS1@g006AS1Ag006]S1Bg01M@S1Cf3O1O2Q1AQ!s2%g01NXS1Dp,1vO1O2O2g01\kp,1vp,1C!s5$^9g01<og01>1!sN%g01_:Q!up$;:S1E!ug$!u_&FO1S1Gg0095S1H!s=$g01_]g01`9Q1GQ!s;&O2dO3O2!sD$2o!t?,S1IQ1@Q!u1$7;S1JQ1Jg014<g015MS1K!tb$6^S1L!s0$81S1M!u5'Q!up$=GS1NQ!s<'g008XS1O!tG$!tv,P!s6$E!s%1!sB&QO1S1RO1S1SO1S1TO1S1UO2S1VO2g00=cS1WQ1=g00>=S1X!t9+!sy$!xN$YO2S1ZQ1BO3S1[O2S1\O2S1]g00;_!uc,!u`$NQ1Bg009mS1^!u?'S1_!sB'JQ!s='!u8'!s%+QO1!u#%`O1S1aO1S1bO2Q1VO2Q!tp$Q1X!sd1!z@$cO2S1d!tk&eO2S1f!vi$`\!th9OYS1g!th,h!th-g!th7E!s/'!t`$i!ts%!ty'jO2S1k!tr3!sn+!vW$l!tj&mO2S1n!tj$ah!tj9AfS1o!tj,p!tj-o!zk+ARS1q!y:,V!si&A!u,$!}P$rQ!sG/N!s4+Q1OQ!yA&!xy$sO2S1tO2O2S1uO2S1v!tl$c5!tl9GIS1w!tl,x!tl-!s=&Q!}2,!tg0B!s?0N!s4+Q!tL'yO2S1z!tL$dB!tL2A!tL$1R@S1{!tL,|!tL-{!v:+eOS1}!tQ0g009SS1~!sU$!wh%!sG&!w]%20!s='{!s=-!tI&!ur&Q!sz/A!sg-!vm+!}#%FO1S21O1S22O1S23O2S24O2!vd-!t4+!yF0!tH+YO2S25!tP&!v8$26O2S27!v8$f\!v89?dS28!to/!s4'!{/'!~j+29!#5m'gl!ss9i;S2:!wr/!s4'!ud-8O1S2;O2S2<!st&jJ!st2!sw+0PeS2=!sw0!s4&Q!sd%!sU2R2S2>!sU0>!sU5!sR&S?S2?!sR0?!sR0!tk&kZ!tk,g00\DS2@g01l!#8g0n9S2A!#3f,b!s<$oG!uO-2A!~:-jO2g020U!uo/!xQ%!}2+S2B!sZ$!}r&!s@-!#;N&21c!sf5!|9+S2C!sf$!|l5!sf+31!tn2!yb+!zq+g024?!ua/25NS2Dg01;hS2EQ2E!#8A,KO2S2FQ1LO2S2G!|l$K!s4&H!v;04g026P!tK/DQ2GQ2H!vA04g027!#8q-2B!sO-!v644!uN+8n!s[/C!s[-!v'4!s[,:=!t^8!v144g02;L!sR1!uR-!u84<[!sR>!u;5g02=j!sX>!u85g02?9!sX>!u88@Hp!vv3!u/-!v|@AWp!v|3!sa0!w&>Bf!tv2!s^/!tv8D5!sX2!tg3!v0:EDp!uV4!sa5!tA5!ty+FSp!u\4!t83!sg@Gb!sg-1A!|5-!#8G,22!#6Y$IO2S2J!|n$I1!s^2kQ2G!s@$JBp,1vQ1?fWfVfUO3fTfR!ud$KPS2KfTO1g02Lc!sL'XfWfVO3S2LfUfSO4g01OeS2MfU!w?+g01Q5!yE-!#;j+2Ng01SMS2Og02N0S2PQ2L!sW$ThS2Q!sN'!tM$OE!tA'YfXfWO3S2RfVfT!sC$PTS2Sg00?`S2TfV!#AbBFO1S2UO1S2V!#A`'2WO2S2XQ1Pg00@hS2YQ2Yg00AGS2Z!sH%[!#D@32Q2U!sB%\O1S2]!sr'^g02QXS2_Q1=g01WDS2`Q2PQ2R!sH$2O7g02Rk!uH'ZfYfXO3S2afWfUO4Q2SQ2TfW!u>C!s+$29O1S2b!tG%c!#D&,2dO2S2eQ1PQ!u181EQ14!sT,f!s/'gQ!u-'X]S2h!u-$a!u--T:!u-'[fZfYO3S2ifXfV!u-+X!u-E!w?,!tD'jO2S2kQ1rQ!w@$Q2[O1S2lO1S2m!sj-E!s/0!#@Z$n!sr3o!u8+Z6S2p!u8$i!u8-UJ!u8'\f[fZO3fYfW!y_$VXS2qQ20O1S2r!uE&Z!}9-!#Mc$!tn$Z!}I-!t>+[PS2sQ2PQ1?f]f\f[O3S2t!tI'!}n+W!}6$Q2tfZfX!vV+Z!#3E,!t73q!t712X>S2ug02YXS2vQ!t1,g02Zm!uT'^f]f\O3S2wf[fY!t6+[!#3l,!t63Cg02\;S2xQ2wO1!t?-]PS2yQ2v!s>&!t:&^!{&+_f^f]O3S2zf\fZO4g0054S2!vX$f\!s_$zO1O3g02`8!s['`f_f^O3f]f[O4g010>S2|!sX$]O2g02a!~S+af`f_O3S2}f^f\!t,$>]S2~Q2Tf^Q1JQ2FQ1HQ2]O1S30O2S31!y_'!s%%mO1S32!y8&33g02bTS34Q2xQ2}!s=$5g02cl!t?'bfaf`O3f_f]!y0$e<S35f_!#=I$!u=$fA!sR'cfbfaO3f`f^O4Q35f`!#?p/3g02gQ!sS'dfcfbO3faf_!sS%a!#=e/3g02ha!sS'efdfcO3fbf`!sS%!#=463g02j1!sY'ffefdO3fcfaO4Q2rQ35fd!#9<53!zL'3OXfffc!#F8%!#Sp%C3S36g03Q2S37!sE%S38O1Q36ffO1O3!sS/DOS39Q!sE%9!sE5HVS3:!sE&:!sE5J3S3;!sE&;!sE/g01V5S3<Q2u!sE%2u!sd03<Q2y!s@&y!s~5ElS3=!s~&=!sE5KQS3>!sE&>!sE5TMS3?!sE&?!sE5UgS3@!sE&@!sE'!sB&NAS3A!sB$fc!#M>&!s$1!sp+Q36Q37fgfdO2S3B!v~%g!t;0Q39Q!s@%9!s@4:!s@&:!s@4;!s@&;!s@0!vj&B!vj%g!vj5!s@$y!st4=!st&=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!s=%A!s=$fd!vQ7Q!#_j$Q1?fiQ37fhfeO2fgO3g00WES3Cffg00XH!#Z^82bO1S3DO1S3EO1S3FO2S3GO1S3Hg03<jS3IQ33g00LoS3JfeO1O2O3O3f0!wl0iffO2!wi%i!wi57fjfgO2S3K!wr%j!wr5!s@$:!s@4;!s@&;!s@0!wr&K!wr%j!wr5!s@$y!st4=!st&=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!wr+KO1fg!wr9!v51kfhO2S3L!v5%k!v55!s@$:!s@4;!s@&;!s@0!v5&L!v5%k!v55!s@$y!st4=!st&=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!v5+LO1fh!v55!{#-mQ37flfiO2fkO3Q3CfjQ3HQ!zB$Q3J!yr$!z=2!vf$mfj!z=%9fm!vc57fnfkO2S3M!vl%n!vl5!s@$;!s@0!vl&M!vl%n!vl5!s@$y!st4=!st&=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!vl+MO1fk!vl7!uq1oflO2S3N!uq%o!uq5!s@$;!s@0!uq&N!uq%o!uq5!s@$y!st4=!st&=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!uq+NO1fl!uq3!y]-qQ37fpfmO2fo!y]%n!y]0m!y]5!vJ$qfn!y]%:fq!vG57frfoO2S3O!vP%r!vP5O!vP%r!vP5!s@$y!s@0!vP&!st$=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!vP+OO1fo!vP5!uU1sfpO2S3P!uU%s!uU5P!uU%s!uU5!s@$y!s@0!uU&!st$=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!uU+PO1fp!uU1!x}-uQ37ftfqO2fs!x}%r!x}0q!x}5!v-$ufr!x}%;fu!v'57fvfsO2S3Q!v4%v!v45!s@$y!s@0!v4&Q!v4%v!v45!s@$>!s@4?!s@&?!s@4@!s@&@!s@'!v4+QO1fs!v43!u91wftO2S3R!u9%w!u95!s@$y!s@0!u9&R!u9%w!u95!s@$>!s@4?!s@&?!s@4@!s@&@!s@'!u9+RO1ft!u9/!xE-yQ37fxfuO2fw!xE%v!xE0u!xE1!uj+yfv!xE$2ufy!ug57fzfwO2S3S!up%z!up5S!up%z!up5!s@$>!s@4?!s@&?!s@4@!s@&@!s@'!up+SO1fw!up1!tu1{fxO2S3T!tu%{!tu5T!tu%{!tu5!s@$>!s@4?!s@&?!s@4@!s@&@!s@'!tu+TO1fx!tu,!we-}Q37f|fyO2f{!we%z!we0y!we5!uN$}fz!we%yf}!uK57f~f{O2S3U!uT%~!uT5!s@$>!s@4?!s@&?!s@4@!s@&@!s@'!uT+UO1f{!uT/!tY0p+01@f|O2S3V!t\$!s7$!t_5!sC$>!sC7?!sC&?!sC7@!sC&@!sC-!th+VO1f|!th'!w<,p+01B!ti&Af}O2!sb%!wE$~!wE0}!#5K4!uJ'Bf~!#5N$!uG$B!uG5!sL$C!t%%2S3W!uV+C!uV5W!uV+C!uV5W!uV+C!uV2WO1!u1&!wA4!tO'D!u[$O2S3X!tO+D!tO5X!tO+D!tO5X!tO+D!tO2X!tO%A!tO%!w$1F!tP&E!v>%!w'$D!w'$!uA$!w-/!sH%!w14!u:'F!ur%2!u7+F!u75!sO$G!t2%2S3Y!uF+G!uF5Y!uF+G!uF2Y!uF%D!uF'!t04H!uH$O2S3Z!t0+H!t05Z!t0+H!t02Z!t0%EO3!vN3J!t1&I!uX%!vN$H!vN+G!vN3F!vN5!ts'!sF$G!vN%!t%%!tp5!sO$K!t2%2S3[!u#+K!u#2[!u#%HO3!v/0!si'L!u%$O2S3\!si+L!si2\!si%IO3!uh1N!sj&M!tr%!uh$L!uh+K!uh3J!uh5!tT'N!u0%2!tQ+N!tQ2!sL$O!t/%2!t]%LO3g02kA!t_-Q!sO&P!td$O2S3]!s^$O3S3^!te&N!te3MO1O2S3_O3S3`Q1:!vC$Ag02lOg01<ES3aQ19f0O2S3bO2Q1NQ3bg02m_O2O2g02noS3cQ1<!tH$f1O1Q1<!u1$<f0g00i0S3dQ1;O1O3i201opB0120fjf1f0O2!te&P!te3O!te%ef!#sr$oM!sL&GQ3ef1g00]DS3f!#rP,YO2S3g!$-L&!$6b,!s7%!sE$h!s4'Z!#}8&!s+%S3ig00[\S3jQ1PQ1UO2S3k!#~,&PO2S3l!sa'UO!#~F'V!sl'S3m!s/'n!sN'!s\$oQ2@g00\`S3p!t$%f1O3pB0000i212Ha!v+$1S3qQ!sS$!sd'VO2S3r!tr+!sI$sQ!tm%2!zn$tQ!tb+2I!tb+2J!tb,u!s/'v!t&&!tR%2I!tR,!tL'w!tL02JO2S3x!tL1y!tL';O2S3z!tL-;!tL,<!tL,{!s/'|!tL1;!tL5}!tL1<O2S3~!tL040!tL&1sO2S41!tL,1s!wV,t!tL+4!s/+3!tL01s!tL444!w@1tO2S45!tL16Q3f!$8D147!sW'!$9b'Q!yv,l!yv248!sh$!#`$'cO2S49!sT'^!zk3c!s1,d!sp3:!}k$!uI$of4f0f1O2i221!y`%2S4;Q3oQ!u8$!s5$<f5g00^5S4=g00^Og00_5!z`'O2Q3leS4>O1S4?Q42!|t%!t'%9!t'%!s~'@Q3oQ!w^$!s5$Af:Q!s^%BQ3{p+01S!s^&>!s^1C!s^$x!s^'Df?!s^&EQ3up+01V!s^&C!s^1F!s^$r!s^'GfD!s^&HQ3mp-0!#h;$_VS4Ig00`6S4JO1g004TS4KQ!s3&`bS4LQ1=f1O2S4Mg00a@S4NQ1=!sE$a^S4Og00bBS4P!s;'bmS4Qg00cLS4RQ4Rg00clS4Sg00dLS4TQ!sQ&Q4QQ!sG$Q!sB$e0S4U!sB;TS4V!u#%f?S4WQ1=Q1BO2S4Xg00fbS4Yg00gIS4Z!sA$3O2S4[O4g00glS4\O7S4]g00hLS4^!t27f3O6S4_O7S4`Q3dQ4RO1Q!t]9Q!tX$Q!tH$iRS4ag00j9S4b!s<$[Q!tl%3FO2S4cO3S4dO4Q4\O7O8g00j\!sz,SO2S4eg00k>f0f2Q!yx$l0S4fg00lPS4gO2Q1WQ!s6$m0f0f2O2Q4gO3dg00m\!u|%f1O3O4S4hi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!yF$6i274__p!s4%7S4i!y8%Q1!$=/%f0O2!xs%j!|i'Jf1!u]&k!|s-126!s+$7S4lf0Q1!}m,p+01bO3i287__arith!tW$8i297__sat57!s7$9i2:!s7&6!s7$:i2;2z!sT%;i2<!sC&5!s7$<i2=!s7&4!s7$=!sN'>!s=&3!s7$>i2?!s7&2!s7$?!sN'@!s=&1!s7$@i2A!s7&0!s7$A!sN'B!s=%48!s7$Bi2C!s7&9!s7$C!sT-@!t0->!td-<!s+$:!s+$9i2D!t7&!sx%DQ3gQ3iQ3kQ3nQ3qQ3sQ3tQ3vQ3wQ3yQ3zQ3|Q3}Q40Q41Q43Q44Q46Q47Q48Q49Q!#52,4;Q4<Q!#4A04@Q4AQ!#3u04CQ4DQ!#3Q04FQ4GQ!#3,&!xv&4I!~q$Q!~y&Q4MQ!~e&Q4O!|59!~G8Q4_!s@<!|}@!|m11bO2S4mO3S4nQ!~[$n;S4o!sJ$!sG%PO2S4pQ11Q1TO1O3S4q!}>&Q!~a:4O6S4rO7O7S4s!~cJ!td%d!tC'cO2S4tO3S4uQ4aQ!t_&pQ19O3S4v!~g+Q4eQ4!{7%!z\%!zy%5!}B%!}:%i2E4__p!#7v$ES4w!wS,1@f1!}P'Jf0!v+&xQ1VO2f2O2O2S4y!}]$JQ4k!te&z!#?E,!}^/!s+$ES4{f0Q1eQ1_!}g2!ti%!za%9!z~-;!{8-=!s8-!{V%?!s8-!{t%A!s8-B!s+$!|@T!s+$D!uO&3Gg007XS4|g0088S4}Q1;Q3eO2O1O2S4~!uf$e!|]0!|3%!vc&=g01D5S50Q4Jg01DUS51g01EAS52!sD%EjS53Q1=Q32O2S54Q!s?$Q!s:%2lO2S55!s4'ZO2S56O3O3g01FSS57O2Q!t&$Q51!s_1mO2!s7'!se+!$/g$O2S58O3O3Q!se$!}'&!s7$!#=&+n^S59!yo$LQ1=f!ti$:f1g00o<S5;!zj$O4S5<!}X[!{X@!{O%!$7t4!s%28!$5k0!s$'S5=O2S5>!|+$!#=B$!$ZC%2S5?!}W+!tP?5?Q4Y!tV7!$:3'E!$7N,!#}W$c!t\9!t`%@O2!}O'7!~U,O!#?q9oZS5A!vVVnQ4aQ5>!uYH!w'K!un429!u_=!ug,BO2S5C!wI$[!upK!yC<]Q4r!sd,g030YS5D!z-md!vV$!y1Pu!uK+O6O8O8!#6nBi2F4__x!#6h$F!#6|$!#3''!#T~$Q5=f!$SJ$f1Q!yH$2Q1~!#48$f!$Rk$S5EQ5=!#K@$5Bf1!#\1'NQ1Bf2O2f4O!$TL'Jf3!#Ar$5F!s=%Nf4Q1JQ5F!#7T$5G!#Ut$1B_S5H!#L0-!s+2!#7m&F!#7s$!#BP$!#Vq$5O2!#7q'f4p!#_r&NO!#B4$8i2G6__sat!#@v$Gi2H!s6%!#A?$Hi2I!s6%!#Af$IQ2q!u5&3G!t1&!}m$!#SD%5IQ4~O2O2O1eO7O6i2J2Hx!vl$Ji2K1!s1%KQ2KQ3`O1S5JeQ5Jeg03B5Q2T!ti$!$I',3CFg03DUQ2Op+01QQ!$H_+S5KQ2!sR,O3g03EbS5L!tg$_fgg03Fo!#B+hK!#B+5N!#B+5Q!#B+5T!#B+4Q!#B%X!#KZK!~30S5M!#?QHS5N!tj'!#IT%!xH%O!#IL55Pf0Q1n!wD+p+01_O3S5Q!yl%!#=@,!#>f~!#>fF!xo~!xo\!#Gu~!#Gu]jO2O3S5RQ4YQ!#GO,!#G4$5S!z=I5R!z=$!#FeP!#F]$!#FZ=jO2S5T!#FZ-5U!#6w+!sD$V!#FY?f0Q1mQ1h!zq24S5W!t]$!#FY~!#FYX!#^i'5LO2S5X!#FH&!{6~!{6XQ4iQ!#U<6`O!x]%!vx~!vxSS5Y!v^~!v^\wQ!#N69`!#N6~!#N6aQ4|Q!#N+%_O2O1S5ZO2S5[!ze%S5\!#N20!v^,!#B0%!#5S2!#KpD!#H@Wb!#DA&mO3S5]!#;a/!#4wF!#EK'O7S5^!#5Y'!tZW!#5p%!t`+cO3S5_!#J&H!s[%_Q4tO3S5`!#I,1!#6cGF!w?&!#F0$5Ef0!#E}%T!#E}$S5a!sB'VQ1Jf2!#Er%b!#jf%JQ5b!#En%c!sX%!#EV4f0!#kf,!#4n%fy!~g0G!s+$H!s+$Ii2L!#E4$!sH%L!#Gu&kQ3G!tl&[!#m3,S5dO2e!tt'X!sK%!s:$O?Q2MQ3`!#64+2NQ5KO4e!s>62OQ2PQ3^O1S5e!#E%,O4eg031=S5f!#Eb'2X!$cB%2^!$\u$Q2`!~8$!#nk$GQ3_ff!#3[~!#3[Z!|m3!#Ui$!|r,!z,@p!yw$p!zZ+!ys9!wq$PQ1PO2f0!xQ-!#4W~!#4WO4|Q2[O1!tp$eS5g!#J+~!#J+~!#J+d!#Cp02W!#Cp$h!#C'P!#J<0!#BZ$2WO2S5i!#BW6Q!#J+~!#J+~!#J+~!#J+n!#HaJ!#94%hg032MS5j!~A'!xz%^!$/w$S5k!#I/e!#Hd&Q5ig0330S5lQ1P!t3$S5mO2S5n!#Hu?Q!#H]~!#H]Y5YQ5\Q3f!%3I15oQ1|!$$=+25!$#K15p!z+C!$+9$3O2S5q!$+9,3!$+9+4!sz3r!$+603!$&h35s!$+60!sh/!sF$t!{LGQ!#C&[!#AYa!zB$!#AKI!#A=$!#4s+!#A=P!#@|+nQ!#@r&5cQ5i!#@hLp!$=}$S5u!t4$8!z&ei2M!#x\%!s7%Mi2N!s7%6!#<O$Ni2O!s7&!#`/$O!#b`'Q2XQ5mO2!#Aq-2XO2O2eO@!$vt$Q3`!#@_7Q5!$h=$7eQ!#A1-!$}M&!$||&Q2h!#A12eQ!#<D~!#<D~!#<Dud!#<D$v!#<DedO2S5w!#<D~!#<D~!#<D~!#<D~!#<DVvQ!#<?2g!#<?&x!#<?owQ!#<:%gO2S5yO2S5z!#<:~!#<:}5oQ!#;dC5qQ5rQ5sQ!#:P~!#:Pex!#:PTv!#:Pbz!#:P/w!#:P8Q!#:5l!s+$M!s+$N!s+$!#9l-eQ5y!#9l1e!#9l4!#9B5!#9l9!%6>$mQ!%5X&Q2p!#9l2d!#Sw~!#Sw~!#Sw;!#kG$rO2S5{!y:${!#T&Fr!sY$!#T&~!#T&`mO1S5|!ts$e!#>d~!#>d~!#>ds!#pt%}!#>dejO2S5~!#>d~!#>d~!#>d~!#>d~!#>dV}!#>d%5{!xu'o!#>d%60!#>do~Q5lQ1r!t-$S61O2S62!#>d~!#>d~!#>d~!#>d~!#>d4!xS%!#>dP}!#>da62!#>d/~!#>d~!#>dDkQ61!#>d1k!#>d4!#>:5!#>d,2r!#>g+O!%L?JQ2sp+01R!#>}'!$cf,NO!|/$3fdf0O1!#4OhL!#4O5O!#4O5R!#4O5U!#?;v!%v:&S64Q4aQ64!#?@F!vq&!sc+!#?J6S6!$SC$!#?M~!#?MG!$Fu%!t}-S66e!#3Fv!$1/r5MQ4_!$Am,!$6jJ!$/M'!#>M$!$YN&Q!$6k6f0Q27!|<+p+01T!#w7/!~Rs!w=y!uh'!#7cV!$52:r!$5L`5?O3S67!$5D1!$Um85O6!$GF0!t0IjQ1=Q64!t9$O3S68!#>j/S69!#8iH!#>s-S6!vm11@f2!$6%,f!|L$;!$6$$!$z`%!$5}%5l!|o'!$6A%6<!#?@8F!#?F-S6=f0Q26Q1|!%wz,!zL0!#3M$!zLy!#7z~!#7zY!$5E8a!$5E~!$5EY6>!v^~!v^\!$5E;a!$5E~!$5Ek63!$\K%6?!$5B%6@!#Fj}!#6069Q1=Q5:f1!$[D%3O2S6AO4!$6@|!$ZE%E!#=6'BQ4mO3Q!$K0/6C!#GlA7Q4aQ6B!#G?'!#Hb`8!#TL+6B!$6M$6D!#HpG!s[&DQ4t!u:2O7S6E!#7;Hi2P4__x3!s4$PS6!$6^'=!$Uk+2Q1bO2!$6h&6;!#6w$!#IW&<Q5F!#Gu%G!$6P:!s+$PS6G!#to/!#7-6B!|L0!#J${!#I,'!#9E+!&%},!#JA,6?!%ve,O2eO@i2Q3Hwn!vO$QQ!%oB&!%-;%OQ3HQ63O3S6H!#J:M!%oN$!#4'$!%1/$Qp+01NO2S6Ip+01PO3O1!#KH$!v|%eQ3c!%Ez$!sE%1!s3$!tX$6H!%odJf0O2S6JO!#='$2g035>S6K!%|a,BO!s<$^S6L!%3J%!sB/3S6MQ2qQ6MO1S6NO2Q6LQ6MQ6N!v30!%1H$eO3S6O!tiK!uO&R!uj%f0Q6MQ3c!tO$B!sE$!t--R!%2P2Q!s\$3S6P!t=<f0!t60T!t6%i2R1z!v'$Rg036>S6Q!t5,Q!t53P!#3K$RO3S6S!uO=!t6/S!sY%TO6!uf+f0O6i2S2E!$%s$Sf0O1Q6N!#Ps+Q!vRF6TQ3GQ6Rf!#chiN!#;r5Q!#;r5T!#;r5WQ2@Q!#NT~!#NTG66eS6U!v+~!v+O!#>x-5NQ!$\g$v!xF+p!#BX~!#BX\!v[~!v[[6:Q6=f0Q1uQ1p!#4:,!vg0!#I@-!vg~!vg~!vg~!vg&!#Iv9c!#Iv~!#IvZV!v^~!v^\!#Iv;c!#Iv~!#IvlR!#Iv&W!#Iv&X!#Ivw6FQ!#C}1!}k7F!#C}~!#C},!#<7&!#C}-!&H8'!#C}-W!sR+!#C}%!#=3+i2T1si2U1ei2V1nn200112T01021112U1112Vi2W2s!#c5$WQ2uQ3]O1fEO6!#h5+!#A?LQ2v!$U>$6Y!#@5$!#D''yp!#D'6!&3Y<!sU'!#Cz+Q6K!s>&O!#Cv%Q!#Cq+!s>/3S6ZQ2qQ6ZO1!sK5P!sK+[!sK$[O1!t_'O!t_CQ!ua,!uF$!#Cz+!t0/Q!t0+\!#D756P!t4<!#Cp+!t+$!#Cp%!#Ck$Q!#Cf$6S!tr=!sb/!#CD%]O6!tc&R!#CE$!#C?,2qQ6\O1!#CD/!uuARO1Q6]!#CE%dQ!#@B~!#@Bdz!uD+p!$j;~!$j;\!v[~!v[Z!#cn$!s%/Q!#Si+!s%'!%5t2!%6^'8Q!%6H$!%5\1!#Y<2!s+-!#YC$6O2S6^f4!#qc&O4f2!sA&5O2S6_O4f1Q!#YeF!#hl:!#h188O6!#iF`6BO3!#iCG9O6S6`!%1f^!$/\BY!#[w&5!%5m'!t[;:O6O7S6a!tY~!tY$29!tYD;O6S6b!v4zb!s+,5C!#x&,iO1S6cO2S6dO3!%7[23EO1S6eO1O1S6fO2S6gO3S6hQ4!%;@'4O2S6i!uPB<O6S6j!uP]!s|9=O6!$%@A?!#a#:69!%6R$!%6VD!#oh,Pi2X4__x4!s4$Xi2Y4__x!sN%Yi2Z4__x!sV%Z!s+$!#p@%i2[4__p!#`7$[i2\4__p!sj%\i2]4__p!sj%]i2^4__p!sj%^!#4,G1@f6!#q5-2O!&j0$f7O!%7a/6O2S6kf9!s:%6kf;O!%7n+Q1JQ5BQ6cO2Q!xU%lf6O2f=!sJ$f?Q1Af5f6!#r+,5!#r+-!s?%!#r%/!s+;!#b61!s+$X!s+$Y!s+$Z!#rY-!s+$[!s+$\!s+$]!s+$^f0!#zU$!#<u%jO1O2Q1\Q1fQ1nQ1yQ1x!%`7,!#F<'!%gL'!&[\'!se'!#;a0p+01bp+01cp+01dp+01fO!#:m$!#;u~!#;uR6VQ!#Iox!z0C=!%J0833!%J0+!%J,$[O2Q!%J$7!#;J=6^f4!#;4%7O2O4f2!#;N,!sW'6_f3!s=,!#n6ED!#6/T5?g033MQ4X!#3D&6!#4lB!#m\9!#nUB!#</+i!#l|$!#4_6!#:4q!#7e&2b!#:4+6`!t>E!#;n~!um+Q!#;Kz!#:W/F!up-j!w0~!%InNaQ!#<9'!#:K-E!#:K+!#:OP!#:G$!#:?$!#:7$i2_4__x!#:9$_!#:E-!#:=$!#:5$!~aE1WQ1=f!#O?$Q!%IS&!#t#+3!#t#$1!$+,+f4!$+?+!$3=&8O2!#:0&!#:D$8O2!#:7&6k!#9u%Q1AQ6lf9O2f?!sc/7!t&$f7f9O!%L7/7!#:9-8!sB%Jf9!%+|$6m!t`'Q6mQ1c!#;o&!#:WC!#:cT_!#:i:f0!#:K+!$5p,!#:Q,!#:H4^!#:Q/a!#:Q,f?p!%M'&Vp+01Yp+01Zp+01[p+01]O!#9\$!#Z=~!'+J-!#Z=-!#S'&!#Z>3!sS&!#Z>3!#Z/8!t:$WQ2y!#Z%$A!#Z%/!#TP<Q2x!#Yr%n!#Uc,Q!#Z$/1=!&4j%PO1!{<$@Q2~!#Z'&!&XT-BO2S6oQ33!#\z/36Q6I!su$5S6p!sd=cO2S6qQ2mQ39!sX%5S6r!sV=YO2S6sQ33f0O5!sM=HQ3DO1S6tO2S6u!tk'!v0'3:!tk-v!sl?17O1S6wO2S6x!ts$;!ts+y!s^?2\O1S6zO2S6{Q33Q3>!s^&!s[03G!#vv$Q3A!sE%!t#$|!t_@`O1S6}O2S6~!uM$!%6@&5S70!s_<2;O2S71Q33!',T'O5S72!u9@fO1S73O2S74!s_$>!s_,!w@=30O2S76!sW$?!sW,7!t8?6eO1S78O2S79!v/$?!vK'!u|<!%a,$!&qP%S7:O2S7;!wg$@!wg'7!'/%'O2O2S7=!s5/!|g$R!{N'>!{N1!zn%!zD2!z3$!{y&Q!t/%>!sM$!yV$!x|2!xc$!z`$!tE??!tE=!t&C!u&&!tW&?!sM$!yN$!xs%!xH%!wm%!wB2!w%$!ti%!v?0!tu=@!tuO!tZU!u~&!uA&!sD/;Q2mf0O5!tuGp+01M!tpN!}:4f0!}U'!u,;!tj4!v9&!u0$!td,S7A!tu8!tC'p+01NQ!#606!w-&O2!#3,,!sT&!#5x%!sH'!sF4!z[-!sF8!#5Y5!t<>!#5A%!st<!z@-!sF7!#5,,!sI'!sk6!#4m1!sE2!#4[2!sE3!#4A1!sE3!#4/1!sE3!z6-P!#3o+!sC&!xI-P!xI1!s$/Q!z#[!t4$!tC$!y?3f`!tV,P!y8<R!wz6Q!y80S!ui4Q!y80!sF8!y8:S!t<9!y8-!st8!y8-!sF7!y82S!y86Q!y8AQ!y8AQ!y8AQ!y8AQ!y80S!y81Q!y80S!y8A!s\+R!wh0T!tA4R!wh0!sF8!wh:T!wh6R!wh0!st8!wh-!sF7!wh2T!wh6R!whAR!whAR!whAR!whAR!wh0T!wh1R!wh0T!wh;!sw+!$:i%S!$:i2!|x%3S7B!}C8!$?{%U!sQ%2S7C!wP2Q7B!xd+Q!sD$!sB2!x`-U!sD5!#F56!t29!#Eq&!t27!xV-!t25!#4B-R!sb5!xM;Q7B!xK=!sC$!xI;!sC$!xG;!sC$!xE-U!xE,!sA$!xC-U!xC;O2O2f0!xz,T!}-0V!y_4U!wL0W!sF7!}-:W!}-6U!}-0!st8!wV-!sF7!}-2W!}-6U!}-AU!}-AU!}-AU!}-AU!wg0W!wg,!sC&!wi-WO!}-Cp+01V!wF0X!t?4V!wF<X!wF6V!wF0!st8!wF-!sF7!wF2X!wF6V!wFAV!wFAV!wFAV!wFAV!wF0X!wF1V!wF0X!wF9!su+!#5L%W!#5L2V!#5L&D!#5L>Y!sQ%2S7E!#4@3D!#5L,E!u90!sB$!x^-Y!sD5!#5L7!t28!#5L'!t26!xT-!t25!#5L-V!sb5!#5L<D!#5L>D!#5L>D!#5L>D!xC0Y!xC,!sA$!xA-YO!#5LIX!w+0Z!y]4Y!|d<[!|d6Y!|d0[!st7!w6-!sF7!|d2[!|d6Y!|dAY!|dAY!|dAY!|dAY!wG0[!wG,!sC&!wI-[O!|dAp+01Z!v|<\!v|6Z!v|0\!tk4Z!v|0!sF7!v|2\!v|6Z!v|AZ!v|AZ!v|AZ!v|AZ!v|0\!v|1Z!v|0\!v|7!ss+!#4`%[!#4`2Z!#4`&F!#4`>]!sQ%2S7G!#3T3F!#4`,G!u70!sB$!|Z-]!sD5!#4`7!t28!#4`'!t26!xR-!t25!#4`-Z!sb5!#4`<F!#4`>F!#4`>F!#4`>F!xA0]!xA,!sA$!x?-]O!#4`I\!|B<^!|B6]!|B0_!z14]!vn0!sF7!|B2_!|B6]!|BA]!|BA]!|BA]!|BA]!w#0_!w#,!sC&!w%-_O!|B?!v`$!vL0`!t;4^!vL0!sF7!vL2`!vL6^!vLA^!vLA^!vLA^!vLA^!vL0`!vL1^!vL0`!vL5!sq+!#3f%_!#3f2^!#3f&H!#3f>a!sQ%2S7I!~Z4H!#3f,!#lu17!#h%0a!sD5!#3f7!t28!#3f'!t26!xP-!t25!#3f-^!sb5!#3f<H!#3f>H!#3f>H!#3f>!#gA0a!x?,!sA$!x=-aO!#3fI`!{j0b!yY4a!v@0c!sF6!{j2c!{j6a!{jAa!{jAa!{jAa!{jAa!vQ0c!vQ,!sC&!vS-cO!{j=!v<$!v&0d!t94b!v&3d!v&6b!v&Ab!v&Ab!v&Ab!v&Ab!v&0d!v&1b!v&0d!v&3!zD,!~l%c!~l3b!~l'J!~l?e!sQ%2S7K!}`4J!~l-K!u30!sB$!~l-e!sD5!~l8!t28!~l+!t26!xN-!t25!~l/b!sb5!~l=J!~l?J!~l?J!~l?J!x=0e!x=,!sA$!x;-eO!~lJd!ux0f!yW4e!{H3g!{H6e!{HAe!{HAe!{HAe!{HAe!v10g!v1,!sC&!v3-gO!{H;!ur$!u`3h!u`6f!u`Af!u`Af!u`Af!u`Af!u`0h!u`1f!u`0h!u`1!yX,!~$%g!~$3f!~$'L!~$?i!sQ%2S7M!|t4L!~$-M!u10!sB$!~$-i!sD5!~$8!t28!~$+!t26!{--!t25!~$/f!sb5!~$=L!~$?L!~$?L!~$?L!x;0i!x;,!sA$!x9-iO!~$Jh!z~3j!z~6i!z~Ai!z~Ai!z~Ai!z~Ai!ui0kO!z~0i!uk0kO!z~9!uM$!u9Aj!u9Aj!u9Aj!u9Aj!u90l!u91j!u90l!u9/!xg,!}7%k!}73j!}7'N!}7?m!sQ%2S7O!|'4!$%Q+Q!sD$!sB2!}7-m!sD5!}78!t28!}7+!t26!}7-!t25!}7/j!sb5!}7=!$%8=!sC$!}7=!$%4=!sC$!x9-m!x9,!sA$!x7-mO!}7Jl!zWAm!zWAm!zWAm!zWAm!uD0oO!zW0m!uF0oO!zW7p+01n!tpAn!tpAn!tpAn!tp/20!tp1n!tp/!sC%!|G9o!|G3n!|G'P!|G>21!sQ%2S7Q!{;4P!|G-Q!y;2P!|G/21!sD5!|G8!t28!|G+!t26!|G,!t26!|G/n!sb5!|G=P!|G?P!|G?P!|G?P!x701!x7,!sA$!x5-1O!|GI20!z6@21!z6@21!z6@21!t}03!z6021!u#03!z66p+022!tOA2!tOA2!tO04!tO12!tO04!tO'!w5,!{]$23!{]222!{]'R!{]?5!sQ%2S7!$4'2Q7!$0U+Q7!$3_0!sB$!{]-5!sD5!{]8!t28!{]+!t26!{]-!t25!{]-!ud$!sb2!{]=!$0<=!sC$!{]=!$08=!sC$!x5-5!x5,!sA$!x3-5O!{]J4!ymA5!ymA5!t^07!ym15!t`07!ym4p+026!t-A6!t-08!t-16!t-0!sC$!zs57!zs36!zs'T!zs?9!sQ%2S7U!yg4!$-B+Q7!$1:2T!zs09!sD5!zs8!t28!zs+!t26!zs-!t25!zs/6!sb5!zs=T!zs?T!zs?T!zs?T!x309!x3,!sA$!x1-9O!zsJ8!yLA9!t?0;!yL19!tA0;!yL2p+02:!se0<!se1:!se0<!ua1!z1%;!z13:!z1'V!z1?!yH$:O2S7!$492Q7V!z1-!$3m0!sB$!z1-=!sD5!z18!t28!z1+!t26!z1-!t25!z1/:!sb5!z1=!$0l=!sC$!z1=!$0h=!sC$!x1-=!z1/!$0d/!sA%!z1G<!sx0>!y'1=!sz0?O1O5g00YMS7X!y00>!y03=O1O2S7YO3S7Z!y3?!t{&2S7[!sY%\!uf0Z!y6-[O1S7]O5S7^!sH1!y<-@O1O5S7_!sG1!y?8!t>&`O5S7a!sV1!yE+!tA$bO5S7c!sH1!yK-!tA&d!sG0!yN/!wQ$S7e!sh1!yQ2S7f!sF0!yT3S7g!sF1!yW2S7h!sF1!yZ2S7i!sF1!xc-!u8&j!sD-!xd-!sD&kO2S7lO2S7mO2S7nO2S7oO2S7pO2S7qO2S7rO2S7sO2S7tO2S7uO2g00YhS7v!ye&>!xx&7\Q3GQ7Yf]!%8@g2;!%8@42>!%8@42A!%8@42D!%8@4Q1!&=%~!&=%2XO3S7w!$s9&!&<y\1BO2S7x!&6e6!%P932PO3S7y!t$$!%>>~!%>>~!%>>:!x|s!y#]!'T'O7w!&|H$7zQ!&<{d!'S<'7x!'gl$!'3^B!%Rg22PO4S7{!t8$!%Rj~!%RjX6oQ4|Q33O1S7|O2S7}!'3`m!yVp!%ZI$Q!|y~!|yZS7~!vL~!vL\wQ4{Q!z6~!z6ZS8!%9f$!%Y}07Y!%Y}%8!+z#$eS82!vs~!vs[!#4k@!%{>V!#4R%d!%/;G!'ay$!#;$+7!#5#@Q1!%z[+!'Ap%BO2S83!'ue%Jf0!%+6$84O!%+6&84!$}7$85Q83O!%+:$126!%]O,O1S8!'P=%!xF-!#4|~!#4|G!u^$7}!%&8'81Q6oO2O2eO=Q7XQ7^Q7uQ!#Av-qQ2mQ7]!#Av%Y!#Av~!#Av~!#AvmtO3S87!#Ave!yX$8!&Wq7!#Aa~!#Aa~!#Aa~!#Aa~!#Aa@87Q5{O3S89!#Aan88Q1r!#AaAQ!#AI~!#AI`qQ5|O2S8:!#AA%7~Q!#:+~!#:+~!#:+Q!xu&!#:+N!#36+!#:+TcO2S8;!yB%!#9z&85Q8;!#9o+Q!#9b~!#9b_8:!#9b/q!#9b-_Q7t!#9b/!#YN0!#9i%U!#9i~!#9i~!#9im!%^`$YO2O3S8<!#9qeYO2S8=!#9q~!#9q~!#9q~!#9q~!#9qV<!#?W%>!#9qo=!#TTD!#9q~!#9qasQ7|O2S8?!#9q~!#9q~!#9q\>!#9qT<!#9q\YO2S8@!yB%!#9q-@!#9q~!#9qk?!#9q/s!#9q-aQ7s!#9q/uQ33Q7`!#9j%Q!#9j~!#9j~!#9jr6t!#9j$A!#9jd6tO2S8B!#9j~!#9j~!#9j~!#9j~!#9jVA!#9j%C!#9joB!#9j~!#9j~Q1JQ6u!#9j%D!#9j~!#9j~!#9j\C!#9jTA!#9j[!#3,$E!#9j4E!#9j~!#9jkD!#9j/u!#9j-cQ7r!#9j/xQ2mQ7b!#9j%M!#9j~!#9j~!#9jsw!#9j$F!#9jewO2S8G!#9j~!#9j~!#9j~!#9j~!#9jVF!#_I%H!#9joG!#_I~!#_I~Q1JQ6x!#_I%I!#9j~!#9j~!#9j\H!#9jTF!#9j\wO2S8J!#_I4J!#9j~!#9jkI!#9j/x!#9j-dQ7q!#9j/!$8V0!#9q%I!#9q~!#9q~!#9qsz!#9q$K!#9qezO2S8L!#9q~!#9q~!#9q~!#9q~!#9qVK!#L]%M!#9qoL!#L]~!#L]~Q1JQ6{!#L]%N!#9q~!#9q~!#9q\M!#9qTK!#9q\zO2S8O!#L]4O!#9q~!#9qkN!#9q/{!#9q-eQ7pg03Jk!#9s'!$K&1!yj$!$4U,7|!|=&eO7!sh$fQ7o!#:[/!$KI/!#:Z%A!#:Z~!#:Z~!#:Zs}!#:Z$P!#:Ze}O2S8Q!#:Z~!#:Z~!#:Z~!#:Z~!#:ZVP!#:Z%R!#:ZoQ!#:Z~!#:Z~Q1JQ6~!#:Z%S!#:Z~!#:Z~!#:Z\R!#:ZTP!#:Z\}O2S8T!#:Z4T!#:Z~!#:ZkS!#:Z/~!#:Z-gQ7n!#9p-!$]s0!#9p%=!#9p~!#9p~!#9pr2;O2S8UO3S8V!#9sd!st%W!#9s~!#9s~!#9s~!#9s~!#9sVV!#9s%X!#9soW!#9s~!#9s~Q1JQ71!#9s%Y!#9s~!#9s~!#9s\X!#9sTV!#9s[!#3,$Z!#9s4Z!#9s~!#9skY!#9s-71!#9s-hQ7m!#9s/!$pH/!#9s%9!#9s~!#9s~!#9sr73O2S8[O3S8\!#9sd!st%]!#9s~!#9s~!#9s~!#9s~!#9sV\!#9s%^!#9so]!#9s~!#9s~Q1JQ74!#9s%_!#9s~!#9s~!#9s\^!#9sT\!#9s[!#3,$`!#9s4`!#9s~!#9sk_!#9s/4!#9s-iQ7l!#9s/!%&u/!#9s%5!#9s~!#9s~!#9sr30O2S8aO3S8b!#9sd!st%c!#9s~!#9s~!#9s~!#9s~!#9sVb!#9s%d!#9soc!#9s~!#9s~Q1JQ76!#9s%e!#9s~!#9s~!#9s\d!#9sTb!#9s[!#3,$f!#9s4f!#9s~!#9ske!#9s/6!#9s-jQ7k!#9s/!%=J0!#9t%1!#Li~!#Li~!#Lis8!#rP$g!#Lfe8O2S8h!#9q~!#9q~!#9q~!#9q~!#9qVg!#9q%i!#9qoh!#9q~!#9q~Q1JQ79!#9q%j!#9q~!#9q~!#9q\i!#9qTg!#Lf\8O2S8k!#9q4k!#9q~!#9qkj!#9q/9!#9q'!#9h,!%On0!#9h%0!#9h~!#9h~!#9hs:O2S8lO3S8m!#9ke!st$n!#9k~!#9k~!#9k~!#9k~!#9kVm!$Sd%o!#9kon!$Sd~!$Sd~Q1JQ7;!$Sd%p!#9k~!#9k~!#9k\o!#9kTm!#9k\:O2S8q!$Sd4q!#9k~!#9kkp!#9k/;!#9k%O4!s$9i2`3Z88!v&$`i2a3Z9!|U%a!-Im$n200100001012!s/$00i2b1H!sK$bi2c3Z8!+<J$c!sX+1!sX3!sS'd3Z7!':e$d!sSEe3Z6!'fA$e!sSEf3Z5!u/%f!sSEg3Z4!ui%g!sSEh3Z4!s3%h!sSEi3Z3!uW%i!sSEj3Z2!uW%j!sSEk3Z1!uW%k!sSEl2Z!uV%l!sREm2Z!s2%m!sR=Q3A!'P#$0O6Q3@!s2%1O6Q3?!s2%5O6Q3>!s2%9O6Q3=!s2%=O6Q!/5r$Q3`Q3]O3e!s6-6YO3eg038gp!'>-'_f_!+rz~!+rzZ!+RtZg01G?S8rQ1=Q!s+%5?Q6dO3S8sQ6gO3S8t!#;;%6d!s7&u!+Q#1!t5BnQ4aQ8t!#5F+!#<W&!u'X!#6<$s!tI'!sjW!'_L$!#7U+!sj;!'va[8sQ8U!vC&!#8cN!sd,[O3!vN,!tnxa!tn`l!tn/!tW`!+Yy'!tWX!'zJ112Q1!/IQ$1O1S8vO2!tv-!s$+!#C+F!,h801JQ2EQ2Ef1Q6cO2S8w!'uz$8xQ1JQ6c!s4&y!+Xv+4xQ8xO2O!'bs&4zQ2Ef2!se&z!s>'f2Q4k!s3&!'w/&8z!-XY$!s?%!sa$!s<%7!-iU'!sT130!sT8:!sT'!sQ-1b!sQ7!vG$!s$-!#ES3Ff0!'bp,!%m<+1I!+q}~!vY&5[!/\h/!v`%{!vx+!s?+!#?=$!v9/{!vg%!#?V&5[!s<&!vg9{!#gp%|!sW6!vj5{!vj%!sQ4!vj3eg01!#91$5Z!$Z%$!/H$$Q3`O2eQ1IQ1]!#Sx'1OQ8|Q33Q34p!'W2%3GQ63f_!#Gng!+i{o!#N%\!'ql\!#9h+_!+twK!#Tf,!#;#$4[!#;#%}Q!#zI$~!#TiV!'nS'0!'oJ,B!xs$w!y_%90!#O,6!'lh%M!|R,b!+<6~!+<6~!+<6B!z+r!z/t!-38Y[!-2z6!#V<O~!#i%$91!#V<e!-3,+f0!-2z,!#4U%9!%]F%9!%~@D[!{6%!-oY/!zd0!t[%!#Vw~!#VwX8|!#id$93!#Vw%6>Q!+t}~!#Hm~!#Hm2!#4a%8}!#HI$94Q!#HL&!+#8J]Q4aQ94!#HLh!zp%!,>BO!#6\+!#BW_0!+9P,95Q8y!#6t+5EQ95!#=e'AQ9!,>s/90!#@`<!'pw'!{N-J!#@`~!#@`%93!#>v'6?Q8|O!#k?%!&<,$6HQ31!#>C/O5ei2n5Csp_o!so$n!&As&`!sQ+Q6n!sO$g03:KS96!#Qh$!/u/$3HQ3_f]O6Q35Q3`!/^z&eQ!sM'!v$,b!sS&\!sS+!sB-!sY0!$s=&1!/ML$_f[!sY,!sB,!sY0!&At&!+$b'!s_%Z!s_,!sH3O3eQ2r!sh&O!/^|4Q3HQ63fZf0O1!+T8%Q!/_R$Q6H!/_S<eOCi2o3F1!-lU$oi2p3F1!#Ve$p!#\G10!#W94q2F9!s2$q!sREr2F!#X9$r!sREs2F!#8-$s!sREt2F!uf%t!#Xe1!sR6u2F!|q%u!sREv2F!#[:$v!sREw2F!+Eh$w!sREx2F!#\g$x!sREy2F!w_%y!sR?2!sR$z6Mmap_!,Og$zi2{!s6%P!s6${i2|!s6%S!s6$|i2}!s6%Z!s6$}i2~!s6%!-s3$~i305MoutcpB2130i313Mfr!s3$1i323Mzs!s3$2i334Mout!s4$3i344Minp!s4$4i354Mwin!s4$5i366Mcode!s`%6i375Mwork!s5$7i385Mlen!sD%8i393Ms!tM%9i3:4Mrod!s4$:i3;3CSb!s3$;i3<5Csp47!s5$<i3=3CP!u{$3=i3>3CI!s3%>i3?3CI!v,$3?i3@3CS!s@%@i3A3CS!s@%Ai3B3CSI!s3$Bi3C3CZ!sM%Ci3D3CZO!s3$Di3E3CZ!sM%Ei3F3CZ!vx$3Fi3G3Cf!sZ%Gi3H3Cf!t%%Hi3I3Cf!sZ%Ii3J3Cf!sZ%Ji3K3Cf!wQ$3Ki3L3Co!sg%Li3M3Co!sg%Mi3N3Co!sg%Ni3O3Co!sg%Oi3P3Co!sg%Pi3Q7Cnofas!w\%Qi3R6Chook!vz%Ri3S5CTOT!yR$3Si3T6Cflush!s6$Ti3U3CWB!s3$Ui3V3CP!sP%Vi3W3CI!s3%Wi3X2C!tN%Xi3Y3CZ!tu%Yi3Z3Cs!xr%Zi3[4Cre!tX%[i3\4HputpB013\i3]2HM!s2$]i3^1m!s1$^i3_1!s<%_i3`1r!s1$`i3a1c!s1$!/&w$To").
Qed.

  (* [comment removed for export] *)
  Lemma LMEM_store_fscratch : forall s c r M (o : Z) bs,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    ((o = 64 \/ o = 112) /\ length bs = 8%nat) ->
    LMEM v (mkW s c r) (wbytes M (zw (cv_sp v - 224 + o)) bs).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflArmLib6p ()) [] "#,h/p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g01Gbg002]g01ICg0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1000g0046S1<g004TS1=Q1:O1g01J\S1>p,1vg01KjS1?f5f4f3O3f2O3g00<lS1@g006AS1Ag006]S1Bg01M@S1Cf4O1O2Q1AQ!s2%g01NXS1Dp,1vO1O2O2Q!sc$9SS1Eg00=cS1FQ1<f3g0095S1GQ!u:%HO3Q!s@&Q1G!ux2;:S1IQ1IQ!u~'JO1S1KO1!s4%LO1S1MO3O2S1NQ1Fg03RMS1Og0088S1PQ1:f2O2g00@hS1QQ!s%7g00AGS1R!sx%SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO3!uN$Q1E!u&&4Q!u7-4Q!t[%!s5$OQ!tN%!s6$YO3Q!w2%Q1?f9f8f7!w%$WES1Zf6g00XHS1[g007;S1\g01;hS1]g0181S1^!vs%!v='!ul$_O1S1`O2S1af5O2O1f4O3O3f0!tj,6!tj/6!tj&S1b!tm06!tm&g01\kp,1vp,1CO2g01^9g01<og01>1!tO%g01_:!y|$I!tW$!wZ&cO1S1d!tl$3!sK%]g01`9Q!s;,O2dO3O2!sD$2o!t5,S1e!vm$AQ1\Q!un$4<g015MS1f!tS$6^S1gO2Q!uz'!ym'=GS1h!s<+g008XS1i!v@'!tg&j!s6$I!s%'!yR$kO1S1lO1S1mO1S1nO2S1o!wy&<g00>=S1pQ!w906O1S1qO2S1rQ1BO3S1sO2S1tO2S1ug00;_!uG,!uD$hQ1Bg009mS!s=$!u,'!s?$\Q!s:'Q1MO2Q!tK,Q1p!sB-G!~%$S1wO2S1x!tF$O2S1y!v4$`\!t@9OYS1z!t@'S1{!tC-z!yZ1!s%%!x5%_!|]%!|c'|O2S1}!tg3!sf+!v#$~!v#%20O2S21!tb$ah!tb9AfS22!tb+23!tb,!s='g01ARS24!vI,oO2S25!y0'GQ14O1S26Q!sJ/h!s4+Q1iQ!xZ&lO1S27O2S28O2S29O2S2:O2S2;!tr$c5!tr9GIS2<!tr,=!tr-!s=&Q!#50+!v8&!tj%B!s?0h!s4+Q28O2O2S2>O2S2?!tL$dB!tL2A!tL$1R@S2@!tL,A!tL-@!v@+eOS2B!v@2C!~J$@!wl&!sE'!wa&D!s='@!s=0E!tJ&!us&Q!s{/A!sj-!vq+!|J%cO1S2FO1S2GO1S2HO2S2IO2S2J!vh-!t:+!yP/!tN,qO2S2K!tV&LO2!v?%MO2S2N!v?$f\!v?9?dS2O!tu0!s4&!{4'!#8n'2P!#9r$g01gl!ss9i;S2Q!wy/!s4'!uj'!uR$R!sl&jJ!sl2!so+0PeS2S!so0!s4&Q!sd%!sU2R2S2T!sU0T!sU5!sR&S?S2U!sR0U!sR0!tk&kZ!tk,g00\DS2Vg01l!#7n0n9S2W!#3|0g01oG!uO-2W!~?-|O2g020U!uo/!xL%!}4+S2XQ2W!}w+!s@-!#?X&21c!sf4!|8,S2Y!sf$!|k5!sf+31!tn1!y]+!zo,g024?!ua/25NS2ZQ1]!s%$!#7i'fO2S2[Q1gO2S2\Q1\Q1f!s4&]!v604g026P!tF/ZQ2\Q2]!v<04g027!#8A-2X!sO,!v154!uI+8n!s[/Y!s[-!u~4!s[,:=!t^7!v+54g02;L!sR1!uR-!u84<[!sR=!u;6g02=j!sX>!u85g02?9!sX>!u88@Hp!vv3!u/-!v|@AWp!v|3!sa0!w&>Bf!tv2!s^/!tv8D5!sX1!tg4!v0:EDp!yN4!sa5!tA5!ty+FSp!yZ4!t83!sg@Gb!sg-1A!|5-!#8@,!#83$^O1S2_O2S2`!|l$I1!sa2}Q2\!s@$J!t6$Q1?f]f\f[O3fZfW!ug$KPS2afZO1g02Lc!sL'^f]f\O3S2bf[fXO4g01OeS2cf[!wB+g01Q5!yH,!#;g-dg01SMS2eg02N0S2fQ2b!sW$ThS2g!sN'!tM$OE!tA'_f^f]O3S2hf\fY!sC$PTS2ig00?`S2jf\!#A]BcO1S2kO1S2l!#Ac'2mO2S2n!vX$S!#L,1Q12Q2k!sO'o!s/'pg02QXS2qQ1<g01WDS2rQ2fQ2h!sH$2O7g02Rk!u-'`f_f^O3S2sf]fZO4Q2iQ2jf]!t|C!s+$2PO1S2t!tG%u!#Ck,2vO2S2w!u-<1I!#BR%x!sW'y!s/'zQ!u1'X]S2{!u1$s!u1-T:!u1'af`f_O3S2|f^f[!u1+^!u1E!w$,!tD'}O2S2~Q26Q1U!sZ-I!s/02FO1S30!sb231!u$+Z6S32!u$$|!u$-UJ!u$'bfaf`O3f_f\!y8$VXS33Q2DO1S3!u5'`!#@`,!#LK$Q1QQ1R!|}-!t>+[PS35Q2fQ1?fcfbfaO3S36!tI'!}J+W!|g$Q36f`f]O!t7-2!t7;4!t712X>S37g02YXS38Q!t1,g02Zm!uT'dfcfbO3S39faf^!t6+a!#3H,!t621Cg02\;S3:Q39O1!t?-]PS3;Q38!s>&!t:&^!zu+efdfcO3S3<fbf_O4g0054S3=p,1vfb!s_$<O1O3g02`8!s['ffefdO3fcf`!~r$0>S3>!sX$cO2g02a!~++gfffeO3S3?fdfa!t,$>]S3@Q2jfdQ1\Q2[Q1GQ2oO1S3AO2S3BQ1Yg02bTS3CQ3:Q3?!u-$5g02cl!s}'hfgffO3fefb!xn$e<S3Dfe!#<c$!t{$fA!sR'ifhfgO3fffcO4Q3Dff!#?2/3g02gQ!sS'jfifhO3fgfd!sS%g!#=#/3g02ha!sS'kfjfiO3fhfe!sS%h!#9D53g02j1!sY'lfkfjO3fiffO4Q3!s\$j!#8V53!z2+noS3EQ1OQ1Y!s+$!#R]%7XS3Ff0O1Q1wO3i201npB0120g00^5S3GQ1<Q1wO2S3H!#V@%hO2S3IfaO6!#Ik%3FQ3I!sh&g02k!vQ+nfmflO3S3JQ1ZfkQ1[!~i$afjO2S3KO1S3LfiO3S3MQ19!#G7$g02lOg01<ES3NQ18f0O2S3O!#E'$3Og02m_O2O2Q3EQ1;fmf1O1Q1;!tY$;f0g00i0S3PQ1:O1O3i211o!uG$1fBf1f0O2Q1Zfm!tY,lO2S3QO1S3Rfkf!#=L$oMfmQ3Qfkf1g03RlS3S!#Y:/kO2S3T!#[+%!uy+TO1S3U!u|$S3Vg03SSS3W!s\$<!se%O1Q3F!sX%O1!s?$Og03T8!sk+!uC$!wV%!t%&O!u'$3g03TU!u6%O3i221y!uK$2i231x!s1$3S3XQ3TQ3UQ!w{%3UO2!x[$wQ3HO<fdO4S3YQ3Vg00[7S3Z!uC&!uw$[O1S3\!#R@%3FQ!s7%]O2S3^g00]DS3_!#O@13`Q2A!#Rr&!s7$a!s4&2K!#IN&!s+%S3bQ3_!#?`,!sT$c!sb'!#[0+!sh+1r!sh3dg00[\S3eQ1jQ1nO2S3f!#K,&!yd$g!sa'n!#KF+o!sl'S3h!s/'i!sN'!s\$jQ2Vg00\`S3k!t$%f!|C$0000i242Ha!v{$4S3lQ!sS$!sd'oO2S3m!tr+!sI$nQ!tm%2_O2S3oQ!tb+2_!#Mj+`!tb,p!s/'q!t&&!tR%2_!tR,!tL'r!tL02`O2S3s!tL1t!tL'HO2S3u!tL-H!tL,I!vv3v!tI1H!tI5w!tI1!sh/!sF$x!tF&1!tF$y!tF,1!tF-R!ul,z!s/'{!tI01!tI6|!tI1RO2S3}!tL1~!ul'7O2S40!ul-7!tL,8!tL+41!s/'2!uo17!tL443!tL18O2S44!tL045!{>$!#^i/46!uu'z!{>6~!wF247!sh$!#9>'wO2S48!sT'v!sh+!s7&w!s1,x!sp39p-0!s%+Q1<!s%/g01D5S4:g00`6S4;g01DUS4<g01EAS4=!sI%EjS4>!sW$SO2S4?Q!s?&344S4@!s1&]!sR%A4!#ff%S4AQ!s\&!#?'$O2S4BO3!s;'RO2S4CO3S4DO3S4Eg01FSS4FO2S4GQ4:Q4;Q4Gg00_VS4HQ4;O1O3O3S4IQ1=!s5$g00n^S4JQ1<Q!s+-g00`bS4KQ1<f4O2S4Lf5g00o<S4MQ1<O1O4S4Nf2Q!sI%3O2S4OO4f1!sk/Q!sR&f5!sM&5O2S4PO4S4Qf5!sD'O4O4S4Rg00a@S4S!s:$g00a^S4Tg00bBS4U!s;'bmS4Vg00cLS4WQ4Wg00clS4Xg00dLS4YQ!sQ&Q4VQ!sG$Q!sB$e0S4Z!sB;TS4[!uh%f?S4\!vv$BO2S4]g00iRS4^g00gIS4_!sA$I!#I~$4`O2S4!#Ac$glS4bO7S4cg00hLS4d!t:7f7O6S4eO7Q3PQ4WO1Q4T!sN7Q!u=9Q!u89Q!u3$Q!t{$fbS4fQ!tv&5O2O4Q!tf%gQ!ta:8O6S4h!ta{Q!t\+2PO2S4i!t_+j!t_;9O6S4k!t_xg00j9S4l!tj$!s+%!x[%!#Nn4!s%8!#Me&4`!#M%0!s$5S4mO2!t+'!y>$nO3!t<9!#P]$!s]'oO2S4pO3S4qQ4^!x8'!|k$r!vZ+s!vZ;:O6S4t!vZDg00oZS4u!x@V!t^%2!#4K'vg033MS4w!uS'HO2S4x!ty&!ssBvQ!s^,MO2S4y!s^&O7S4z!u;,!yzC^!x<%g01G?S4{!s=$rQ4nO3S4|Q4vO3S4}!v\+~O8S50O8!s$%g00j\!t-,XO2S51g00k>f0f2Q3Gg00l0S52g00lPS5!#z,%!s6$m0f0f2O2Q53O3dg00m!#3B%f1O3O4S54i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x2!s4$9i2:4__x3!s4$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__p!sl%=i2>4__p!sl%>i2?4__p!sl%?i2@4__p!sl%@S55!#;&=!#jn'f4O2f5O!#ne+f4O2S56f7!s:%56f9O!#kE'\Q1\Q4m!{l$Q!{E$57f3O2f;O2!#|I+5!#|I-5!#~5'!#<y$\Q1]f5!sh$f6O2!#=/0!s+8128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@S58f0Q1tQ1yQ21Q2N!#H],!#?g'!#>o%f}!#G|'fnfqfrfsfvO>i2A7__arith!x=$Ai2B7__sat48!s7$Bi2C!s7&9!s7$Ci2D!s7%50!s7$Di2E!s7&1!s7$Ei2F!s7&2!s7$Fi2G!s7&3!s7$Gi2H!s7&4!s7$Hi2I!s7&5!s7$Ii2J!s7&6!s7$Ji2K!s7&7!s7$Ki2L!s7&!tx%Li2M!s7&!tx%Mi2N!s7%6!tx%Ni2O!s7&!tx%Oi2P4cstr!s4$Pi2Q3Hl!sR%QQ3YQ3VQ3\Q3^Q3`Q3bQ3cQ3dQ3fQ3iQ3lQ3nQ3oQ3qQ3rQ3tQ3uQ3vQ3wQ3xQ3yQ3{Q3|Q3~Q40Q42Q43Q45Q46Q47Q48Q!#By?!~k$!#A<$<!#BO$!#Ap&!~I$9!s:1WO2S5:!s:'BQ4CO3S5;O3O3Q4FO2S5!st'5<Q!#B,,!#B&&!#A272!s626!#AB%6O2S5=O4S5>!#An4Pf6!#AU+S5?f3Q4LO4O4S5@Q!#AZ%!#;a;!#7iE!#x1%2S5A!#7+,wO2S5B!#6%&5C!#<sC!t8@rQ4^g00n;S5DQ!#<\+jO2S5EQ11Q2^!v]$!t='F!#?kz!#<7'KO2S5G!t?+HQ4hO7S5I!#A4~Q1<Q2x!#Bj+5JQ4kO7S5K!tD~!tD$1J!tD-LQ4tO7S5M!tD[!#?\;;O6S5NO7S5O!t&D!#=lJ!#B|$}Q5AO3S5PQ4^Q!yZ%5EQ18O3S5Q!uP+RO8S5S!#=g&O8O8Q51Q!#5d%!#5Y$!#5N$7!#<F$!#<>$!#<6$!#<-$!#;~&R4__x6!s4$R!#<+$!#;|$!#;t$!#;l&T!#3uA!#:d$2!#]@$5UQ1Af1Q2`!#;Z+Bf7O2f8O2S5V!#<4+7O2S5Wf:O2S5XQ1@Q5Wf<!s[+57f5O2S5Yf>!#<#-7!#<#-7!$9J&5Z!#<j+1]f7!#<&$!t?$[f9O2!#V/,!s+J!#<@BR!#<F<\!#<FKQ3F!#^s%|O2!#<U0@fU!#<Y,A!x=$!s+%B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$QQ3Z!#bU$5]!#?r%3UO2S5^!#:\4!x~6!#9l8TO2S5_Q4E!#9H'`!#9H&`!#9H>K!yj$O2S5af1Q4OO4!#8TC!}~:!}{95O6S5b!}LA5AQ4f!#L46!#uy'I!#sI,!#LL$u!#M;=5c!#4N'!#OV\!#4E;6O6S5d!t#F!#4B'g030YS5e!#73l}Q4^Q5A!#L}'eO7O6!#4RW!#480!#4+5@f3Q1hf2Q!vt$!#3=,1!#H}&N!#Hb,]f3!~s%!#IC%f8O2g01B_S5f!~eR!~S0f0Q1hQ!#mp$6O2S5g!#45&afqO2!~@,pO2O!$K]%t!tc$!#T2C7!y\9Q5gO2Q5gfq!#34+5fgfjO!#F8$Ai2S6__sat!#Ec$Si2T!s6%!#F6$Ti2U!s6%!#H/$U!~`%O7O6i2V2H!#lm$V!s+$3Q2aQ3MO1S5heQ5heg03B5Q2jfk!$&G,3CFg03DUQ2efnQ!$%x+S5iQ2d!#c?+3g03EbS5jQ3Kfif?g03FoQ!#or1iO2S5k!#or15kO1S5l!#9X%mQ!#om>3XQ5kQ5l!#nu%5lO!#nu/bO4S5nQ5mQ!#np'jO2S5oO1S5p!#5M&FQ!s7%qO2S5r!#I3B!#I#DfdQ2VQ3jf4f0f1O2i2W1!#ly$WS5sQ3jQ44!yg$WS5tf5!#T5$^Og00_5Q!#mt%O2Q3geS5uO1S5vQ41fg!s{&9!s{%!sv'wQ3jQ3}!sv'xf:Q!s[%yQ3zf!#ht$jf>!s[1z!s[$s!s['{f?!s[&|Q3pfm!s[&C!s[1}!s[$m!s['~fD!s[%60Q3h!}e&!#82%!#8-+KQ1<f1O2S61!#7yZ!#D?E!#\+'62!#6/:3O6S63O7S64!#YrO!t%,5!#5,G=S66!#4j&!#A3&0O2!uz%7!#AX%!s3$8!#4#3=S69f0Q2!#>|+fxO3S6:!~J%!s+$!#=r$Ji2X2z!#T8$X!s+$!#>>$H!s8-!#>\$F!s8-!#>z$D!s8-!#?Fd!#?4&!|u%5pQ!|Pm5sQ5tQ!{d-5wQ5xQ!{@-5zQ5{Q!zt-5}Q5~Q!zP'!zS:!zI\63!zcY!#If$r!#?C&|O2O3S6;Q4f!#In,1Q1mO1O3S6<!#<@'!{194O6S6=O7O7S6>!{3I6;Q4^Q!#Ju'!{0I!#='%!#<z+@f1!{;'\f0!u?$S6?Q1oO2f!$Mw$6!#<r%f!$IQ$S6A!#H\0!{P+!#<E$f0Q20Q1{!{V/4S6!zT%!{V0!s+$!{P~!{PN!#?K%!#IV&5jO2S6C!u^$e!{m1!#[RtQ55Q!#`ZN{!#>u+lfofpfqftO>!u?$!#K#~B212QS6D!v,~!v,&TQ!#NAWzO2O1S6E!v?/@fS!vC-!#ND~!#ND,S6FQ3ZQ5kO1!#?u%5lO2!vD6!ul$!#TD5!#NG1!#`n+!#NP$VO2S6G!s:'?!#a&$6H!#a&+6I!si&!s/+!sr+!s^,@!s+$AQ4?O3S6JQ4BO3S6K!sj+L!sj'L!#OL-!#ar<Lf2!#a6,6M!#O[J!#a1E4O2S6NQ4wQ!#`y+6!#ZYDu!#7}[{!s+-v!#qN$6PQ4pO3S6Q!sK'n!s7&RO3!#?<1S!#7_F6!#[V'6T!#P[[62Q!#P@G!#;$V!#wv$v!tt+UQ!#~HG!w<V!#fP%!#w'H!sS&!#vx,6V!tc,!tLV!wU%!xC%6P!#`O$6W!tZH!s[&WQ6N!xs4XO7!#`na!#=C4!#`?03!#Me$6YQ1E!#S,'Q1]f2!#tk,6Z!s>$`!s4&[!#F5&\Q1AQ6AQ6Z!#T''hQ1Bf2O2S6]!$r4$!#T?&!}6$^f8O2Q1b!t;+f5Q1|O2!#TL%6!#~u$6_f7O2S6`!#ud%\Q6`f8O2S6!$sl$!#ua^!#?G+1tQ2!#8H,oO2O1f!$q'-!#?a&6fVfdfffiO;!w7$!#8J$S!s+$T!s+$Ui2Y!#ST$!#tL$Y!#7p$!u\&6CQ3K!uA+3K!#QD%!$70'O2eO?Q2cQ3!$^_,2dQ5iO4e!s>62eQ2fQ3JO1S6b!#Sp,O4eg031=S6c!#TK$!$Ui'2p!$MI$Q2rfn!$8K$Kfif>!#Hk~!#HkX!#P74!#8\$!#8P+!~5@EQ4^Q5E!}-'!|?:!wP$jQ1jO2f0!xA-!#E%~!#E%[3FQ1SO1!t|$eS6d!#Mg~!#Mg[Q1!#MdV!#SxQ!#MD02m!#MD$e!#L%P!tz%!#Sw&!#KX$2mO2S6f!#KU6Q!#Sj6!s+$!#Sd~!#Sd~!#Sd~!#Sda!#QkJ!#;x%eg032MS6g!~Y'!y-%pO2O3O3S6h!#R9e!#Qn&Q6fg0330S6iQ1j!t3$S6j!#sZ2!#Q|1Q!#Qg~!#Qge6DQ6F!#NI~!$,|2!#y05!#Km5D!#J]'k!#J]&k!#J]-S6l!#J\8Nf2Q4Q!$,+$OO4S6m!z0DT!#FtY5HQ4eO7S6n!#HC\4hO7S6o!#HFZg!$&/$6p!tP[U!$%R$6q!sgC!#GBb!}?$!#G4+5N!#FT-!$$FZ!}f0B!$$8+i2Z4__p!$=l$Z!z<B1AQ6?!#Fo%1!#ES%rQ4o!#]J$s!$$I+5O2S6tf6O2S6uQ1@Q6]!#Eh$v!#Ft+!sC$wf:O2S6xQ1@Q5Yf<O2S6yQ5Z!#H,,\f6Q2mO2Q6jO2Q5[O2f?!$$#K!$=;U!s+$Zf0!tN+Q1af{O2S6zQ6EO2S6{Q2n!#tB%!#X{4!#[y4!#GA+R!#Xg,@!w|$!#Xg~B212QO@!$mH$Q3M!#F_7Q6b!$lx$eQ!#G-'!$si&!$s=&Q2{!#G--=Q!#B5~!#B5~!#B5uv!#B5$|!#B5evO2S6}!#B5~!#B5~!#B5~!#B5~!#B5b|Q!#B02z!#B0&~!#B0o}Q!#B'%zO2S70!#B'~!#B'~!#B'~!#B'Q!#AO,!#A2f!#@kD!#@LD!#@,D!#?f~!#?f$~!#?f~!#?f2!#?^G6sQ6uQ6vQ6xQ!#>]7vO2Q!{y$!#>]~!#>]46{Q2w!#>H~!#>H{!#=y5!#>H6!%13&!%0]&Q32!#>H-<!#^P~!#^P~!#^P:!#7h%6O2S71Q4^Q71!#^[E26!sY$!#^[~!#^[lUO1!t|$e!#CI~!#CI~!#CIs}O2O3S72!#CIe}O2S73!#CI~!#CI~!#CI~!#CI~!#CIa72!#CI%71!y%&31!#CI%74!#CIn73Q6iQ26!t-$S75!#CI~!#CI~!#CI~!#CI~!#CI~!#CI~!#CIS!zu%!#CI~!#CIt}O2Q!{y$!#CI~!#CI8~!#CI~!#CI{!#Bz5!#CI,34!#CL%l!%L%JQ35fo!%3o$\Q1afkO2S76fjf<f0O1!$PA+5o!$P7-5q!$%H$77!$P/CoQ5q!$P/&q!$P/0cO4S78Q77Q5]Q!$^96!#9xSe!#9x2h!#9x2k!#9x2n!#Dyu!w9&O2S79Q4^Q79!#|[F!wn'!sc'!#E06S7!#?7$!#E3~!#E3S!%8L%!u1-S7;eQ!xI0!#8rwQ1!$J~n5Q63!$65,!$Q%J!#5M&!#i|&!$P~%Q!$Pq6f0!#3p-fmO!$/1$!#3I~B!wp$!wR~!wR&!#8L+!|O4J!~[$af!|Z+O!$h0Z6=!$OjavO3S7<Q4fQ!$OO+5!$gK1!spH!#Dj%9!sy$O3S7=!#Db/S7>!#<_M!#<M%S7?!#<50@f2!$OY,f!%x]&f3!$8X$!$OR%6i!}/'!$On$!#E589!#;^-S7@f0Q2MQ2!%xW,!zU-!t}%!zU~!zU~!zU4!#@2A1!#|N'!%Ek+Q4I!$Gf<!$Gl&!%%|-7A!%&j33Q5=O4!%EM;6Q4PO4!sk/!{|E!$mV:!$7U?GQ4wQ4]!zW+BO6!#E_B!|r;c!s@<h!#F0;!sW97BQ4kO7!sv<!$bl[!%&a+7CQ4t!t1>!srE4a!#Gq/!s$&!v[[!%Ff;<O6S7D!t#]!%F-;=O6S7E!$uVu>O6S7F!t#-!%@C&S7G!#K0a!%%S;!s+$Zi2[4__p!%&#$[i2\4__p!s~%\!~LK!%=a'BO3Q!$tB&Q1@Q6tQ1@f7!&09-f6!&-C$7H!$G{$@!sN$wf9O2S7I!$$e+5O2S7Jf:!&'9&!sR%7J!%&E&7J!%&;$@Q6^f@!$Hm%AQ1BQ6!%[]+7K!#Lfc!%%c;!s+$Z!s+$[!s+$!$ZW0LQ2JQ2EQ2C!#8^4!$]p5|!$ZW+AfmfpfqfrfuO!#8s$!#9,~!#9,~!#9,S1!%&h:QQ1YO1S7LO2S7M!$6t&9Q5;O3S7N!$6y&7O!sf&!s/+!so57LO1S7PO2S7Q!sB1YO2S7RQ!%>A-7S!sw'S!$[QH!%>E97Q5=O4S7T!%>;67!#;=-Uf3!sb24!$s}%7O2S7VO4!#:vG!%=dC!#;@V!$]&%kO2S7W!#;K1X!#;KD!%>2[5H!#6P;k!#;mRX!#:b@!#:y[7!#[l/!tM<CQ7D!#;@c5JQ7EO7S7Y!sg[LQ!#9d/!#:ej?O6S7Z!#:e-!%=A%S7[!#^seRi2]4__x!sR%]!#:w@!#:o$!#:gQ<Q5U!%<O+!#:m0Af2!%mD$7\!#QR+8O2S7]Q1@f:!#;+/9!sd$!%RW$!&Cx+!#;+$^f<O2S7_!s=,!sl$`f=!#;31`f?!s0+AO!$]+,6O2S7afCO!%>\,8!%>\-8!%>\&7b!#aT'Q1]f8!%2g$!tU$cf:O2S7d!%>_T!#<$N]!#<-~!#<-'!$^O+{O2O1S7e!#<@-@fAfT!#<D,!#;x$!#<D~!#<D~!#<D=Q!#<AF7MQ!$oR+7f!#;#&f!#;x<P!#\p$g!sg-!$q%,7h!si'!s/>!t5/!#<60!#<>9!$pT$!#;o,5=!%m[-S7i!#;o'7V!#<1-!#;eF!#;+FcO2S7j!$q007k!#<Ewv!#<:1lO6S7m!#7DC!$rCg5A!$rC$7!$r2%7oQ!$r547p!#p7A<Q4^Q7o!sV&O7S7q!#9SY65!#>&ll!v'Br!w>0!#>Tv!$sJ'!#?\?62!#Rng!t]F!%WG$!}l$!xK,sQ!#S3F!#?S[!tfAqQ!%G\-S7tQ7FO7S7u!{ew!$|8$!$vlI!sS&!$vl,7v!tc,!#yEV=!$/]+7nQ6NO3S7w!tZH!s[&wQ7j!}R2O7S7xO8S7y!#z8-!#V0e!#B=H!#9yI!#?|$4!#u:%z!s6&2!#BA0S7{!$wu24!$wu,7|Q6[!%6Y$S7}!#f'%2f3O2Q7|O!s<$~!#Bw+!&mC$!#Bt14!#Vz$80!$y=+B!&mm'@Q56!#C7'h!sj&f<!#Br0!s?%:O2S81!#W#&81!#W#$!#B|&8O2fBO2S8!#B|,:!#B|-:!#B|&83!$yI+8!#hE-9!t>%\Q1]f:!#C:$;O2S84O!$w7&84f<!%O1$!#CC~!#CCF!#C=5C!#C$5!#Bq/!#jB5@fAf_!#C',!#Be$!#~J~!#~J%i2^3Hw!&BI$^Q!&K2&Q1ZflQ1[Q76O1S85fjO3S86!#~DM!&KB%ofnfmO3O1O!&K?,eg035>S87!&jg,BO2g035^S8!&?k&!sB/3S89Q33Q89O1S8:O2Q88Q89Q8:!t~,mQ3RfkO3S8;!&L-JQ37!$$<$O7f0Q89Q3E!}f$B!tN$!t#'o!&C&+nO2!#vf$S8<!t3<f0!t+,q!t+%i2_1z!w&$_g036>S8=!t'&n!t',mO2S8>O1flO3S8?!u;>!t+'pO1O2S8@O!&n_+f0O6i2`2E!&94$`f0O1Q8:!$'N%n!v8F8@Q8>flf=!$'4+3[!%TE/]!#4x$8A!$'4B3[Q3]!&D4&]O!$'4/eO4S8BQ8A!%T=+!uw$CO1S8D!#cT%3FQ!s7%EO2S8F!$'Yeg!$'Y2j!$'Y2m!$'Y2pQ2VQ!$%_~!$%_S7;eS8GQ!v]%8DQ!v8~!v8E!$-k-66Q!%Ql$!}9,fz!$#|/!$?$~!$?$X!vd~!vdZ7?Q!#|?$:Q23!#4a,!vp,!#|?-!vp~!vpg!#|u~!#|uAI!#ht7!#|J$!&B_-5>f6Q5?!#{yz7!#N$1!#{v^hO7S8H!sg[k!s@<t!#L-W!$WE%rO!#zv1!tn+!#wf$!#wh~!#HX%B!#coN80!#HD+8I!#G\+6O2S8Jf7O2S8KQ1@f9!#Gk%!sG$26f6!#E`$!#G5&6wf=!s0+!#c3%5YfAO2Q!%z6%BQ5[O2S8L!#Euu!#b4T9Q25Q23!$E4/!#BD+!#w<3~!#w<-o!%z1%tfwO!~|%!#ax~!#ax$!#3N~!#3NM!#a{'!#v_/!#`V+!#3l8T!#u]57VO4S8M!#4%,!#uH$L!#u+~!#u+F2tO2S8N!#4VQ!#u%_kO7S8O!#4xZ!#4^;5N!#4x]8N!#4x&!#tV&!#4x+[!#V\~!#V\7B!#qsT7H!#qi+!#q_-9O2S8P!#Th$QQ1@f<Q1@f=!#50+9O2f>!#q3,!$,+%!s0$B!#U5-7O2fD!#q0-9!#U2-9!&Eg-!#q,&9!#Tq$:!&FI%2RO2S8R!#5hO!#Tky!#5zc!#q0+}O2O1S8S!#64-@fAfV!#68/!#5f$!#68~B212QfR!#FT~!#FTX!z{0!$M<l!%q<;!$HjY!~g%!#b?'!$H\%!$NF-2!$eWOB!&-D4!%pH$!$Gr%!}4$0!$Gk&O!&gP%f1!$eh<!{3%f0!zj-4!#J7~!#J7lO1Q!';'%a!#c[$8TQ6[!'5r6!#Vy+8C!#Vy-8E!#Vy%U!#VyB8CQ8E!#Vy%8E!#Vy0fO4S8VQ8U!#Vy+nO2S8WO1S8X!#Vy,W!#YV$Y!#?d~!#?dE1!#zd4!$6{&7R!#z+/8Z!sP&!s/+!sY,R!#{?,8[!sN'[!$7@HL!#@\38!$6W%8O2S8\!$Jx/!#z<08!#z<P!#y\D!#xkD!#v~[5HQ!&aLE!#?bT7D!#4;^!#vE'7E!#uz_7s!$4g^5JQ!$4L/!tJRt!$5M:@O6!#BF-!#r$1!#BLfi2a4__x!sR%a!#7E5B!#BZc1<Q7zQ7{Q!#q<-!#A$&!#BI%f>!#8@+5!$mu$!#pg0;O2S8]!$4[&8]!$4Q$!#BX&9O2fE!#BX-;!#BX-;!#BX'!#pa&9!#pa-:!#pa,;!#Bn$<O2S8^!#C2'8^f=!$53$O2S8_!#B}~!#B}'a!#:v4!s+$!#C'V!#Bz=~!#Bz$`p+01@!#q<,!#_?3@fBfAfp!#C5%ufxO!#:v$!#C7~B212Qi2b3Cf!s]%bO!zI%`f0O1i2c1si2d1en200112c00021112d11120i2e2s!$k_$e!$qM,!#oeKQ38!%ml$8a!$qk&87Q1CflO!#qK$Q!#qF'!s;,3S8bQ33Q8bO1!sH2m!sH+c!sH$cO1!te&8;!'=D>fn!tc,;!#qJ,!t#+n!t#+d!#q\58<!t'<!#qD+;!#qD&!v}$_Q!#q:$8?!tf=!s_+!#pw%eO6Q1Cfo!#pu$!wl,!ua$dO1!#pt+!u`>oO1Q8e!#pr$<Q!#l5~!#l5d!v:,fy!#l5~!#l5~!#l5~!#l5>!#91G!#C'16GQ5;!#C'%!#Bw+!$fv=5=f4!#B>+f2!$fD$!&XE`h!#@:W!$nI'5AO3!$o804kO!$c/`!#Bq\4j!$P`$!sdZ!$6{D6!#[y&S8fQ!$de]7E!t<Bv!$89/!#Ah->!#Abm!$4`g@f6!#@c&\!&~6%1oO2f7O2O2Q!$c-$6w!#@}$gQ1@Q7af=O2S8hQ1@f?Q1Af5!&z^$!#@Y%5!#@Y-!s?%!$N5G!#jgg!%ds%BQ1Cp+01J!%,t$!#?r'>Q2=!#?c5!%0y+!']r&!se+!#6R,f{f|f}p+01E!&>c/!#wz~!#wz~!#wzjQ!#6$C5_!#61&JQ4C!#R`,i!#R8&i!#kjC5?f2Q4L!#xX03!$uX~Q1!&9>'!#k,L!#x>D!%rn[4j!%rn$8j!sgC!&t`P!#6dm]!#5N/!#6a1~!#P9q!%>WZ1<Q7{Q8KQ7IQ!#5%$6^!#5%$kQ1bQ1@Q7]f@O2Q!#xX~!#xX4!#4i%Cp+01A!#4:,O2S8l!&LVJ!se+!#x_2!#iK%f{O!#3m$!#x_~!#x_~!#x_:!xS6!#_p5!$p^,6HO3S8m!#49'n!#49&n!#49C4Lf2Q!#xh/!#Cf'!$Z<,f3Q4P!#xz~!#xz@6!#xot!#xP[5J!#`8_L!#DE_!$UJH!#5g~!#EM'Q!%&0/5R!#5g0O!#zL~!#zL&!|DG5UQ8IQ7\Q8QQ!$l&$7^!$Oh&7af@O2Q7b!#^x+;O2S8ofCO2Q!#xx~!#xxFf0Q!#6&UQ!#xX8!#61+!#5k$!#xX~!#xX$!#63~!#633Q!#6,=7N!#R4L4P!#Be-S8p!#C-5!%9`O!#mID!#BCf!#A|D!~O:8f!#Q\|]!#mY/S8q!#PvF!$^_,!tc+62!#BI~012@!#3MBFQ1<f1!$yP1!#BS'8hQ1@Q8JQ1Af6!&UJ$Q6w!#BG~112@!&gVL!#Ox+!#Bn3!#B,,{!%Y}~!%Y}/1Q2ZQ!#|p%!+1i4Q!#{g$8XQ!#{E~!#{E$!xZ7!#3F3!#BM%g!#BV2!$vg%UO2S8r!#Oq%!#B`'s!#B`&s!#C>;!&h^'8rO3!s:'?Q4B!so0t!so't!#{vH!s+$7V!#`'2!s=$8\!'K_'9O2!#|$%8p!#{a~!#{a+!$kA9!$tRB!%Q%+i!$ja$!$t],!#BbZH!#5K~!$qf+k!';A'!#`-^4gQ!%ERF!$q0D!$om-!#8sP!#7`Hi!#aX5x!#DD{ai2f4__x!sR%f!#8$Z!s%'!#|2$1EQ!$na,7!$na'Q1@Q8o!%EZ&8]!$mY'!#Sb%2Q83!s6$PQ1Af9!%20$Q!#zj~!#zj3f!#8ve!#ag&!#zO3!#9/$B!#ax-!#zP&!#zN%f|!%0m~!%0m-i2g3Cf!s3%g!#zP-!#zF8!sN$!#z@-!#uw<Q3:!#z1%u!#w%,Q!#z?'g037Ffkfm!&15$8!%wi~!%wi8Q!#:EDRQ!#U^,v!#93&v!#cL39!$6S-w!sN'w!$6SL!']h/!']S$!#G=L!&zj[!&y`B!#8}+yO3S8xQ!&yn-!#6DD!'[mD!'Zq[62!#V6^6U!#:RG!%{@a!vN&!%FR'!&wy0!#HL~!#HL=!&x<$!&we$!'6R$MO2!&wl&5VQ!'Y@%6!%Uy'af>!#U+%!$3X&7!sZ%7c!#r7$7d!#rp$!#79u!#7#V!'17/!$]\+@fb!'1@~!'1@8O8Q!+D`$Q3MQ8aO3eg038gfk!#5J$7!&-5~!&-5;!#5PJ!#qW+B!#Gh,y!#53&y!sY@!#r%-z!sP@?!sP+!sM3!#II'5_O3S8{!sR$!sP/!t$+!td>8{!t[$!tY&|!s`4!s/+|!s/4!sJ8!%BV8!s$3!#87'!'n:D!#fbE!#6Ee!'i<D!#rxP!#KE9D!s@<E!%?^Q!#:6F|Q4x!#L5$!+$<'!#wZAPQ!&Aj+|!&%M+2yO1S8}O2!'pj'O7!t~y!&=%$AO2O3S8~!u1f!'[2$!+V2&S90!u;2!t|`y!v|h!']$+!+\;%O1S91!tv0!s$+!#;c~!$/'V5U!#]0,!#xS$Ef@Q1EfA!%;[&AQ1\Q6_!+DM$!'4#&6a!s<&!yl$2!$H_%!sT-3AO2S9!sW6!x0$!$J-&!t&+M!t&7!vc$!s$-!#<j~!$/u9!#<V&6z!tj&{Q1aO2!#M;J!'GT2!#=8+!#z&~!#z&,g011N!'6W&eO7Q!+ZN$Q3MO2eQ1eQ1ug00Yh!&9t$1\Q1a!x%&3Q1YQ3!$Fi$76fjf7Q!&8D~!&8DW!{:&!$e=k4s!&3S0!#i%E8~!~C'!&3}T57f0O2S94f!+JQ,\Q6r!wI&5!$dL6!#DO%!yj'{!$F-~!$F-e!yJ~!yJ\!yMs!']zZr!$Dn0!']6$!z;JlQ1<Q8~Q5BO3S96Q!']Anf0!']6,!#7K%95!+R+$!']1A1s!{?%!z_+O2!zj/!ta%!zj~!zj`!u`&3Q3FQ1Y!u2$!']8$!%ez~!%ez1!#=72!%7D-R!#5,\4eO7S9!#UhC!#yU~!#yU+!tV-!+G^+!#AG_!#U~R@Q94!+EI&6t!+E?&7J!+E?&7J!%U;&6^!s:$!&+Se!#UC9!#?+&1t!&+%U?!v@$!$:0~!$:0$!{g~8!'brU!%qp2!%qn-!#XI~!#XI,!~r~!~rD1!#Wu,8m!#VZ16K!$-?1!#T\~!#T\~!#T\c!#</?!#;y$!#O`O!#Cq+7!#ck~!#ckE!#Nt6!#:\&2!#=>$!#Mc,9!#MS~!#MS'!}t]!}r,!$,&~!$,&-=Q3@Q2jQ86Q3B!#LV+O5ei2h5Csp_o!sP$h!sN&3M!sN+Q8u!sO$g03:KS98fk!,=H%3Lfif5O6Q3DQ3M!,#x&eQ!sI$!#v4+M!sO%4!sO+!sA-!sU,!vR+|!sU%3!sU,!sA,!sU+!,8o4!s[$2!t[,!,$+4eQ34Q98!&bQ-!%b{'85fjf2f0O1!$ll%^!,$@$Q!%ca-!,$A2eOCi2i3Hl'!vY$ii2j6Mmap_W!s6$ji2k!s6%!wK%ki2l!s6%!'ad$li2m!s6%Z!s6$mi2n!s6%!+^&$ni2o5Moutc!s5$oi2p3Mf!+Ur$pi2q3Mzs!s3$qi2r4Mou!+^@$ri2s4Min!+^]$si2t4Mwin!s4$ti2u6Mcode!s`%ui2v5Mwork!s5$vi2w5Mlen!sD%wi2x3Ms!tM%xi2y4Mrod!s4$yi2z3CSb!s3$zi2{5Csp4!+XX${i2|3CP!u{%|i2}3CI!s3%}i2~3CI!v,%~i303CS!s@$30i313CS!s@$31i323CS!{K$32i333CZ!sM%3i343CZ!{A$34i353CZ!sM%5i363CZ!vx$36i373Cf!sZ%!tc%g!s+$bi383Cf!sL%8i393Cf!wC$39i3:3Co!sY%:i3;3Co!t\%;i3<3Co!t5%<i3=3Co!sg%=i3>3Co!sg%>i3?7Cnofas!wN$3?i3@6Chook!vl$3@i3A5CTOT0!s5$Ai3B6Cflush!s6$Bi3C3CW!~b$3Ci3D3CP!sP%Di3E3CI!s3%Ei3F2C!tN%Fi3G3CZ!tu%Gi3H3Cs!xd$3Hi3I4Cre!tX%Ii3J2HlpB013Ji3K2Ho!s2$K!,'4$n20010!s#$12!s/&i3L1H!sK$Li3M4Hput!s4$Mi3N2HM!s2$Ni3O2bs!s2$O!|C$1i3P1!sC%Pi3Q1r!s1$Qi3R1c!s1$!#8L$co").
Qed.

  (* [comment removed for export] *)
  Lemma LMEM_store_outc : forall s c r r' M,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v -> ir_put r' = ir_put r -> 0 <= ir_out r' < 2 ^ 64 ->
    LMEM v (mkW s c r') (wbytes M (zw (cv_sp v - 224 + 80)) (Z_to_le_bytes 8 (ir_out r'))).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflArmLib6p ()) [] "#'v~p%1p%2p%3p%4p%5p%6p%7p'2p'3g01Gbg002]g01ICS10Q10g0000S11g000SS12g0011S13Q!s%1g001VS14O1O1S15O1S16O1S17!s7%8O1S19O1S1:g002;Q11Q12Q16!sE%;O1S1<pB1000g01J\p,1vg01KjS1=f4f3f2O3f0O3g00<lS1>g006AS1?g006]S1@g01M@S1Af3O1O2Q1?Q!s2%g01NXS1Bp,1vO1O2O2g00=cS1Cg0046S1D!sO&Q1Af4O1O3Q1>!se$@g02bTS1E!s=$!s]$GS1FQ!s7%g008XS1Gg0095S1H!u{$!us&IQ1HQ!uh%JO2S1K!tE%1\kp,1vp,1C!s5$^9g01<og01>1!tm%g01_:Q!w%$;:S1L!s{/MO1S1N!t$$!tM$1_]g01`9Q!s;,O2dO3O2!sD$2o!t:,!uH%g007;S1OQ1Og014<g015MS1P!tZ$6^S1Q!s0$81S1R!vL'!s`$FQ!s7'Q1GQ!uT&L!s%1!ts&SO1S1TO1S1UO1S1VO1S1WO2S1XO2Q1CQ1Dg00>=S1Y!sz-HQ17O1S1ZO2S1[Q1@O3S1\O2S1]!w=$;_!uA2F!wc$09mS1^!tx3OQ!s:'Q!w[&!s%+!tk$_O1!ty%`O1S1aO2Q!tj,Q1Y!sd1!{#$bO2S1c!te$O2S1d!vD$`\!tb9OYS1e!tb'S1f!te-e!te7L!s/'!t]$g!tk%!tq'hO2S1i!to3!sn+!vN$j!vN&kO2S1l!tj$ah!tj9AfS1m!tj,n!tj-m!z>+ARS1o!vs,XO2S1p!{y'HQ!~7%qQ!sJ/F!s4+!y6-!xn$rO2S1sO2S1tO2S1uO2S1v!tr$c5!tr9GIS1w!tr,x!tr-!s=&Q!~&,!v8&!}e&!s?0F!s4+Q1sO2O2S1yO2S1z!tL$dB!tL2!~M%1R@S1{!tL,|!tL-{!v@+eOS1}!v@2~g009SS20!sX$!wq%!sJ&!wf%21!s='{!s=-!tL&!uu&Q!s}/?!sg-!}'2MO1S22O1S23O1S24O2S25O2S26!vj-!t7+!yR0!tK+ZO2S27!tj&8O2!vA$29O2S2:!vA$f\!vA9?dS2;!tu/!s4'!{>'!~k+2<O!#6n%1gl!ss9i;S2=!w{/!s4'Q!#62'jJ!sa2!sd+0PeS2>!sd0>!sd0!sU2R2S2?!sU0?!sU5!sR&S?S2@!sR0@!sR0!tk&kZ!tk,g00\DS2Ag01l!#860n9S2B!#3_,a!s<$oG!uO-2B!~6-hO2g020U!uo/!xA%!}'+S2C!sZ$!}n&!s@-!#<1&21c!sf5!|/+S2D!sf$!|b5!sf+31!tn2!yR+!zd+g024?!ua/25NS2Eg01;hS2FQ2!#90-PO2S2GQ1QO2S2H!|b$P!s4&I!v;04g026P!tK/EQ2HQ2I!vA04g027!#8g-2C!sO-!v644!uN+8n!s[/D!s[-!v'4!s[,:=!t^8!v144g02;L!sR1!uR-!u84<[!sR>!u;5g02=j!sX>!u85g02?9!sX>!u88@Hp!vv3!u/-!v|@AWp!v|3!sa0!w&>Bf!tv2!s^/!tv8D5!sX2!tg3!v0:EDp!uV4!sa5!tA5!ty+FSp!u\4!t83!sg@Gb!sg-1?!#B?8!#8,$JO1S2KO2S2L!|q$I1!sa2iQ2H!s@$J!tH$Q1=fYfXfWO3fUfT!ug$KPS2MfUO1g02Lc!sL'ZfYfXO3S2NfVfUO4g01OeS2OfV!wB+g01Q5!yH-!#;c+2Pg01SMS2Qg02N0S2RQ2N!sW$ThS2S!sN'!tM$OE!tA'[fZfYO3S2TfWfV!sC$PTS2Ug00?`S2VfW!#AaBMO1S2WO1S2X!#A_'2YO2S2ZQ1Ig00@hS2[Q2[g00AGS2\!sH%]!#D<33Q2W!sf'^!s/'_g02QXS2`Q1Dg01WDS2aQ2RQ2T!sH$2O7g02Rk!uE'\f[fZO3S2b!w7$4Q2UQ2VfX!u;C!s+$2<O1S2c!tG%d!#C~,2eO2S2fQ1IQ!u-81L!#Be$2!#D]%S2h!s/'iQ!u1'X]S2j!u1$b!u1-T:!u1']f\f[O3S2k!xt$!u1'Y!u1E!w?,!tD'lO2S2mQ1qQ!w@$Q2]!s>%n!sg-L!s/0!#@M$o!so3p!u5+Z6S2q!u5$k!u5-UJ!u5'^f]f\O3!ye$4g02VXS2rQ2!sl$s!uB&[!}9-!#M7$!tk$\!}I-!t>+[PS2tQ2RQ1=f_f^f]O3S2u!tI'!}n+W!}3$Q2u!xg$4!t7,m!t7;o!t712X>S2vg02YXS2wQ!t1,g02Zm!uT'`f_f^O3S2x!wl$!t6'\!#3l,!t63Ag02\;S2yQ2xO1!t?-]PS2zQ2w!s>&!t:&^!{&+af`f_O3S2{!vq$4g0054S2|p,1vf]!s_${O1O3g02`8!s['bfaf`O3!vG$4g010>S2!vq$f^O2g02a!~P+cfbfaO3S2~!uJ$4g00>]S30Q2Vf_Q1OQ2GQ1HQ2^O1S31O2S32!y\'!s%%nO1S33O1S34O1S35O1S36Q1EQ2yQ2~!uI$5g02cl!t@'dfcfbO3!uM$4g02e<S37f`!#=J$!u>$fA!sR'efdfcO3!uD$4Q37fa!#?q/3g02gQ!sS'ffefdO3!uG$!sS$b!#=f/3g02ha!sS'gfffeO3!tZ$!sS$c!#:'53g02j1!sY'hfgffO3!ta$4Q2sQ37fe!#9=53!zM+noS38g03RMS39Q36Q39!#Sl'7XS3:f0O1Q1bO3i201npB0120g00^5S3;Q1DQ1bO2g0088S3<Q1;g03<jS3=Q!w$$ff!yE$2S3>g03U8!s<06!#Jt%3:Q3>!t3&g02k!vy+jfifgO3S3?g00WES3@ffg00XH!xc$F!#UV0gO1S3AO2S3BQ!xt%CO1S3DQ!tZ+gO!s=$EO3S3FQ1:!#H|$g02lOg01<ES3GQ19f0O2S3H!#Fp$3Hg02m_O2O2Q38Q1<fhf1O1Q1<!u2$<f0g00i0S3IQ1;O1O3i211o!vC$1fBf1f0O2Q3@fhQ!tW/i!tW%Jf!#?2$oMfhQ3CQ3Jf1g00[7S3KQ!vk$Q3JO2S3LO1S3M!#QY%3:Q3L!sg%Ng00]DS3O!v$-ZO2S3P!#R,&!#Y|,!s7%!sE$Q!s4'[!#H{&!s+%S3Rg00[\S3SQ1IQ1WO2S3T!#Ip&IO2S3U!sa'W!#J1+X!sl'S3V!s/'W!sN'!s\$XQ2Ag00\`S3Y!t$%f!zB$0000i222Ha!vQ$2S3ZQ!sS$!sd'XO2S3[!tr+!sI$\Q!tm%2KO2S3]Q!tb+2K!tb+2L!tb,^!s/'_!t&&!tR%2K!tR,!tL'`!tL02LO2S3a!tL1b!tL&1!w`$c!tL,1J!v0,K!tL,d!s/'e!tL01J!tL5f!ur1!uU$g!tL1h!tL'rO2S3i!tL-r!tL,s!tL,j!s/'k!tL1r!tL5l!tL1sO2S3m!tL1nQ3O!#\'13o!sW'!#]I'Q!yv,j!yv3p!sh$!#5u'bO2S3q!sT'^!zk3b!s1,c!sp3rfe!uF$Xf4f0f1O2i231!y]%3S3sQ3XQ!u5$!s5$tf5Q3;g00^Og00_5!zX'O2Q3UeS3uO1S3vQ3jfh!s{&9!s{%!sv'w!sv$g!sv'xf:Q!s[%yQ3dfk!s[&>!s[1z!s[$a!s['{f?!s[&|Q3^fn!s[&C!s[1}!s[$[!s['~fD!s[%40Q3Vp-0!#7@$_VS41g00`6S42O1g004TS43Q!s3&`bS44Q1Df1O2S45g00a@S46Q1D!sE$a^S47g00bBS48!s;'bmS49g00cLS4:Q4:g00clS4;g00dLS4<Q!sQ&Q49Q!sG$Q!sB$e0S4=!sB;TS4>!u#%j9S4?Q1DQ!s+$g00f?S4@Q1D!#Es6!s%8!#Fu'LQ2<!#C|0!s$7S4AO2Q!t1%3AO2S4BO3Q!tA8!#Gg$!s]'CO2S4DO3S4Eg00iRS4Fg00gIS4G!sb$4O2S4HO4g00glS4IO7S4Jg00hLS4K!v#7f3O6S4LO7Q3IQ4:O1Q!vO9Q!vJ$!tq'@O2S4MQ4F!vP'1G?S4N!sH$HQ4BO3S4O!uV'!xU$PO3S4QO4Q4IO7O8g00j\!t6,;O2S4Rg00k>f0f2!{u%l0S4Sg00lPS4TO2Q1CQ!s6$m0f0f2O2Q4TO3dg00m\!tc%f1O3O4S4Ui244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!{L$7i284__p!s4%8S4!{>&!#^|&OQ1OQ4A!w}$Q!wV%Wf0O2f!~y-OQ2Ff1!xH&X!ux&Y!#3',127!s+$8S4Zf0Q1]!#;S'f{O3i297__arith!to$9i2:7__sat57!s7$:i2;!s7&6!s7$;i2<2z!sT%<i2=!sC&5!s7$=i2>!s7&4!s7$>!sN'?!s=&3!s7$?i2@!s7&2!s7$@!sN'A!s=&1!s7$Ai2B!s7&0!s7$B!sN'C!s=%48!s7$Ci2D!s7&9!s7$D!sT-A!t0-?!td-=!s+$;!s+$:i2E!t7&!sx%Ei2F4cstr!s4$FQ3MQ3NQ3PQ3RQ3TQ3WQ3ZQ3\Q3]Q3_Q3`Q3bQ3cQ3eQ3fQ3hQ3iQ3kQ3lQ3nQ3oQ3pQ3qQ!#7S'sQ3tQ!#6g-wQ3xQ!#6C-zQ3{Q!#5w-}Q3~Q!#5S&!s%%!yA$!s%&g01D5S4[Q42g01DUS4\g01EAS4]!sD%EjS4^!|3$3O2S4_Q!s?$Q!s:%2nO2!s1'\O2S4`O3O3g01FSS4aO2Q41Q42O1O3S4bQ!#6^+n^S4c!sm$!s+/4Q1Df!t4$df4g00o<S4e!}5$O4f2!sL04O2S4ff4Q!sG+O4f1!s4,Q!#7S%Q47!#318!#3H?!#4W$!#xF%2S4gg033MS4h!#3c&bO2S4i!#31%S4j!#4H+!t=WHQ4Fg00n;S4kQ!#4p+IO2S4lQ12Q2JO1O3!t=&!t:D<!tQVMg00fbS4m!us&2WO2!uU+nQ!#7?96O6S4o!ta{Q!t\+16!t\-p!t\;7O6S4q!t\]J!t#;8O6S4r!#9vK!#==$QQ4gO3S4sQ4FQ!xF&lQ19O3S4t!#9['!s$'Q4RQ4UpB212!#5W$!#5n$6!#8>&G4__x!#@r$Gi2H4__x3!s4$Hi2I4__x4!s4$I!#8`$i2J4__p!sV%Ji2K4__p!sV%KS4u!~g8!#PZ$f!#PT$S4vQ1?f1Q2LO!#t~+f5O2S4wf!#u:%4wf8!sD&?Q4W!}J%xf:!#9[%O!#9[%5!#9~$!#9X$yf6O2S4z!#IY,!s+>!#9z&G!s+$H!s+$I!#:4$!s+$J!s+$KS4{!#:@%dQ1l!#H/,!#GN&3:!#Ou&!#PP%p+01C!#S`$O1!#:w+Kf]fyfzf{O<!wE$!#8b$:!#8>,<!#8P,>!s8-!#8n$@!s8-!#94$B!s8-C!s+$!#9XS!s+$E!s+$!#9E%!x-34[Q42Q4\!#7A0]O2S4|!s:1!#]@$O2S4}Q4`O3S4~O3Q!#7P0!#7M&!#6n/2O2S50!#6`-S51!#6cC!|w:!|t94O6S52!|jBg!~s$!#E[4!#F[,!#cm+!#Es$d!#Fb=53!#3_'!#3>u5O6S54!t#,g030YS55!#5zlQQ4FQ4g!#8h&4oO7O6!#3VD!#3N$!#32$!#3&$!~z%!~w4>f2Q1Ff1Q!vG$!~J-1O2f4!s7+!~G%2!#D|$56!~J%57f3O2f6O2g01B_S58!~BF!~60f0Q1FQ!#\C$3O2S59Q1OQ3C!~-5fk!{<$5:O2S5;O1S5<!t~%]!tm$!#M8C8!y69Q59O2Q59!#3$+2fdO!#F_$!~z%FO7O6i2L2Hx!va$Li2M1!s1%MQ2MQ3FO1S5=eQ5=eg03B5Q2Vff!#r:,3CFg03DUQ2QfjQ!#qk+S5>Q2P!#Ul+3g03EbS5?!uv$Ef?g03FoQ!#^#+EO2S5@O1S5!#W%&3:Q!s7%BO2S5C!#E[ec!#E[2f!#E[2i!#E[2l!#E[4!zx$!#3t$!#3r+5!#3SZ!#?&EH!#>z&5DQ4LO7S5E!#=aI!#PN$!sf,F!|hH8S5G!#NP,FQ1@!#N=&S5H!wd%!s3%I!#N,55Jf0!#:e-fwO3S5K!z3-!#:/~!#:/R5AQ!yq~!yqS!yttL!z6Y!#D1$H!#:H&hO2O3S5L!zL$!#D9'2Q1VO1O3S5M!#7g&52O7O7S5N!z^I5L!z^$!#D}+!z[G!#8?%!#86+>f1!zf'Of0!t|$S5OQ1XO2f!$9K$5!#j-$Of!$50$S5Q!#CF0!z{+!#7d$f0Q1kQ1f!{%/4S5R!tZ$!{%~!{%Z!#F'%!#Dd&5?O2S5S!uX$e!{F~!{FTQ4VQ!#Z&3yO!#Xh$!vu~!vuYS5T!v[~!v[VuQ!#JEWA!#JE&S5U!w=,If[fwfxfy!#JH~!#JH^S5V!wE=oQ3p!#Oh2!#Z>+!#Io%!#Ie$d!#YBh!$E$%2S5WQ4hQ!#Y2+5X!#HEAg00oZS5Y!#7+[N!s+-g!#fw$5ZQ4DO3S5[!sK'B!s7&\O3!#>11]!#7%F5[!sV+^!#Jg[5DQ!#JL-!#A?oE!#JG/S5_Q!#ZV/!v}W!#9s%!v^$5ZQ4PO3S5`!#KQ'!w`E5`Q5W!w64a!#Xe+!#L3KH!#:x9!#W~,2!#W~$5bQ20!#Ky'Q56!#j>$5cQ1OQ3A!s4&d!#C3&eQ1?Q5QQ5c!#Lm'FQ1@f2O2f5!#XT%xf7O2!s|+f4Q1hO2Q4y!#XU$4zf4O2!#X:?!#X46!#<8,]Q1l!#L`5m!#We3!#<]+6fVfdffO!#4D$9i2N6__sat!#j&$Ni2O!s6%!#jK$Oi2P!s6%!#jr$Pi2Q!s6%!#9Q$Q!#3X$!uY&5SQ3!$@E&OQ3CQ5BO2!#z\,O2eO?Q2OQ3F!#6a+2PQ5>O4e!s>62QQ2RQ3?O1S5f!#Lo,O4eg031=S5g!#MJ$2Z!$<<%2_!$5o$Q2afj!#{w$CQ3Ef>!#9f~!#9fT!#EZ2!#Y/$!#6K+!|/@l!{|$l!|\+!{o9!wK$IQ1IO2f!xJ%!#B<~!#B<[3:Q2]O1!tv$eS5h!#JS~!#JSUQ!#JPW!#PRQ!#J002Y!#J0$i!#I0P!tz%!#PQ&!#H_$2YO2S5j!#H\6Q!#PD~!#PD~!#PD~!#PDn!#NfJ!#;6%ig032MS5!#Oh&!xz&_O2O3O3S5l!#O4e!#Ni&Q5jg0330S5mQ1I!t3%2S5n!#Nw?Q!#Nb~!#Nb_5TQ!#FO>!#3>~!#3>?!yM6!#j6D5^!#BW`!y>$!#BI+52!yCJG!#3M/1DQ1?Q5OQ2FQ4XQ4C!y8%o!#=~&nQ57O2f3!yE6!#f&%f0!#>D,UO2S5pQ2ZO2!#?x5ZO!tc%!yp~!ypYO@!$NW$Q3F!#?H7Q5!$GR$7eQ!#?o'!$U,&!$TY&Q2j!#?o/=Q!#;&~!#;&~!#;&oe!#;&$q!#;&eeO2S5r!#;&~!#;&~!#;&~!#;&~!#;&VqQ!#:}2i!#:}&s!#:}orQ!#:x%i!#4f$t!#:x~!#:x~!#:x~!#:x~!#:xvs!#:xj!#:e+t!#:eI5pQ2f!#:Z~!#:Z~F!#:37!#:Z6!$fa$nQ!$e~&Q2q!#:Z/<!#SK~!#SK~!#SK5!#q3$qO2S5u!yo$u!#SVFq!sY$!#SV~!#SVfnO1!tv$e!#?O~!#?O~!#?Oml!#?O$v!#?OelO2S5w!#?O~!#?O~!#?O~!#?O~!#?OVv!#?O%5u!xu'p!#?O&x!#?OowQ5!#63$p!#?O$y!#?O~!#?O~!#?O~!#?O~!#?Ovx!#?Oty!#?OMm!#?O~!#?O~F!#?$7!#?O,2s!#?R%g!$}PJQ2t!$<m$Q3C!#oE+h!#x|$zf<f0O1!$:F+5zO2S5{O1S5|Q!$:F+{!sU%}!{@fd!{@3g!{@3j!{@3m!#@Fv!%O6&S5~!zk$~!#@KF!w0&!sc+!#@U6S6!s;%!#@X~!#@XM!$Jr%!u'-S61eQ5|Q5}Q3O!%F/162Q1|!$oH+27!#vY0S63!xqC!$tj$4O2S64!$tj,4O!$tj'5!sz35!$tg04!$qs366!$tg0!sh/!sF$7!z9G!#<%[!$#7:FQ!$im/!$?eJ!#54&!%G2%!$fy'!$?U6f0Q2:!wj+fl!$3U/!y<`i2R!$dH%!ss%Ri2S!s7%!z~&Si2T!s7&!#zg$T!s+$F!yQ&62Q!x{D64Q65Q66Q!wgL!#:S^!wm;2!$>cagO3S68Q4mQ!$>H,4!$QI0!spH!#B0%~!sy$O3S69!#B$/S6:!$P$TS6;!$Oz5!$>m'!$mj$X!#<#$!$#=&f1Q5m!~n'!$?&$!#BS8!$O[/S6<f0Q29Q1|!%S?,!zX,!tw%!zXf!s+$!#Cm$S!s+$!z71!#9y~!#9yM!$>'5z!$>'~!$>'^!vX~!vXV!$>$YB!$0`3fJf\fxfyfz!$aG~!$aG_!#6&~!s%2Q!$6Q+!$>s'!$bX7[Q36O1O2!s<036O2S6=Q!$s%$Q4aO2S6>!sh36=!s['_Q4|!sP+!#7S&!s7%!$@5/!s+0!#C,$f4!$c<%!tA$?O4S6@!$sF15O2S6Af6!$cV,6B!$sI$!$A$E!$`Q:!#7K?gQ4hQ4!#8/&S6CO6S6D!$>+C!sz@!$B;$!uC$E!$B606F!t$C!$B1h5W!$B1$6G!$Ax$6HQ!$A{46I!s}A68Q4FQ6!sV'O7S6J!$A{ZF!#<{;r!ui<!sW96C!v'BH!x@0O7!tH<!$]Q\!$fY+!$h189O6S6K!tI=5D!s`;:O6S6LO7!s$'!$EMw!$wj,2c!$wj+6M!td;;O6S6N!t\]!$zI;<O6S6O!$H+~5W!uU+P!tT;=O6S6QO7S6R!#XN_!#C_%!}D$6G!$HJ$6S!yB+!}yE6SQ6E!}]2O7S6T!$z1+!$HPUIi2U4__x5!s4$Ui2V4__x!sT%V!#E'-!s+$Ki2W4__p!$zY$Wi2X4__p!sb%Xi2Y4__p!sb%Y!#:'G!$z_'@O3Q!$n+&S6U!s?&4!$Ix$6V!$Ix/2Ff4!%5?,6WQ5d!$^6$S6X!#FL%2f3O2Q6WO!s<$Y!#Mo+!%r[$f9Q!%s;,f4!tO%!s3%3!%s&5f4O2S6Z!${o$!s:'3O2f;O!%nU%!s?/9O2S6[f=!s:%6[f?O!$q>,8O2fAO2S6\!$KH+7!#HK-8!st%OQ2Ff9!$|x,6]!$I:'6]f:O2f7!$KmA!s+5!#I<0!$}5-U!s+$V!#IT-!s+$K!s+$W!s+$X!s+$Y!#C/-28Q26Q1~!#C8Ffx!#C53!#JT5@fAf^flfofpfqO!#BO$!#J`}O@i2Z3Hw!%TU$ZQ!%]^&Q3@fgQ3DQ5zO3S6^!#_BM!%]g%kfjfhO3O1O!%]d,eg035>S6_!%ii,@O2g035^S6`!%y'&!sB-3S6aQ2rQ6aO1S6bO2Q6`Q6aQ6b!tw,!%S2$JO3S6c!%^TJQ2v!#a;$O7f0Q6aQ38!tI$!#lH$!t$'j!uy$:O3S6d!t$<f0!sy,!$RC$7i2[1z!vq$[g036>S6e!sx&i!%U-/j!#\l$fO3S6g!u1=!t,+l!sV%hO6!uE+f0O6i2\2E!#[a$\f0O1Q6b!#dC%i!v-F6hQ3CQ6ff=!#c|+6fO2S6iO1S6j!#c|+6!%W-$6k!#MOef!#MO2i!#MO2l!#MO2oQ2AQ!#b&~!#b&M61eS6lQ6jQ!v+~!v+E!#PU-5GQ!$w1$v!xc+!$k4~!$k4`!vX~!vXU6;Q6<f0Q1uQ1n!#4,,!vd,!#Zi-!vd~!vd~!vd~!vd&!#[G6|!$rL~!$rL_6m!v[~!v[V!#[JYD!#[J4Lf^fzf{f|!$rI~!$rI_6nfR!wD~!wDT!#Hs/!%&j~!%&j%!#kGY!$8c$!#Lm'!#k9%!#p~-D!$,ROB!%;I4!%&9$f!%;-'qf0!#jH&!#t]&f1!$,c<!#GZ$f0Q1tQ1p!#6K-!#6B~!#6B`O1Q2EQ2FQ3B!#Mi%oQ5d!&376Q3KQ5;O1S6p!#AJ%5<O2S6q!#cU~!#cU+!#PS9D!#bq<!#cN$5O2S6r!#cN-!#b|+!#bz7!#b[,6Af7!%Vq2!#c@/3!s627!#c6%7O2S6sO4O4!#b|D!#b3D!#aSD!#_f[!#[VCF!#c<&T!#[V,tQ6K!#Z:[6!~w<6N!~w_!#_b'6O!#^a_6MQ6Q!#]iu>O6!tb]!#]9;?!s|0!#[W2!#[YT!s+$U!s+$Vi2]4__x!sL%]!#6;5B012W!s+$X!s+$Yi2^4__p!sX%^!}{N6UQ6VQ!#ZK-9O2!#Yi%f<Q1>f=!#7;+5O2f>!#Yo2:O2S6uf@!#Yo%ufB!#Yo-9O2fD!$~6-8!#Yl-9!#Yl,:!#Yl-v!#Yl+vf;O2!#Z>$S6w!#YoO!#YuN]!#9G4!s+$!#Y{/!s+$^!#Af/!#9h&!$+L,!#Z5G{!#Ax&S6x!#Z8,!#I{3AfDf@fofqfrfsftOF!y]$!#Z:}i2_3CfI!s3$_O@!yh$\f0O1i2`1si2a1en200112`01021112a11120i2b2s!#S,$!#Xt'F!#XgMQ2w!%$n$6y!#Wu$e!#Xl&AfhO1Q!#Xp'6^!&8';!#Xc+z!#X4$O!{y%[Q6_!sn+@!#Zm$!#[<%!s;+3S6zQ2rQ6zO1!sH2i!sH+{!sH${O1!tZ'c!&9_>fj!uV,z!#[?,!t#+j!t#+|!#[Q56d!u_Hm!u_1e!sa$g!tf=!s_+!#Zv%}O6Q1Afk!#Zt$!x_,!ua$|O1!#Zs+!u`>kO1Q6}!#Zq%<Q!#WK~!#WK^z!u;+fx!#WK~!#WK~!#WK~!#WK2!#9>G!$$m2_Q!%cvE!#Co$B!#Cz+?!%sm4!%ALF!#>M9r!#BXX!$81'WO3!$8x06K!#xM^nQ6L!sd]pQ!#x;^!#w:D!#yq%<!#EA'Q!#xR]6Q!$'hD!#xU,!#A|-:!#Avh!s+$!#AhA!#AWH>f6!$<s-2O!$<s%7!#A:06O2S6~f9O2S70Q1>Q6~f;O2S71!#A@+6O2f=O2S72Q1>f?Q1?f5f6O!$=c+5!#AP-!s?&!%qt`!#seQ!$`n$Ap+01EO1O2!#@t,yQ1x!#@e5!#@F+!&Zh'!se'!#6f,!#[]$!%OK$!#5c$!#6q~!#6qYmQ6nfQ!#6y%!#S_~!#6AG6r!#6AK!#Ra&2!s626Q6?!#SB0!#Sa&3!#6e+f6Q4f!#S3h!#RGc_!#4++!%~D0!t>q!$07'g!#S_+73!#S_^!tAL1S!#6_,L!#7w~!#7w$1MO2S74!tA+N!uY}!%RT-75!#8OF!$/v,!tc+5D!#SIj!#8Q;!}=A6U!#Rg+6O2S76f7O2S77Q70Q71Q72Q1>Q76Q1?f6f5O2O2Q6~!#Q?o!#7O5!$+&/!#Pv?!#77+Af{!#7>,f@fn!#PQ%wO!#5n$!$'e~1Q2EQ!#cW%!&mm4Q6pQ!#cD~!#cD$!xL6!#6i-!$G:>|Q4}!$G:Mff2!#6P,!#6m1?f5!sC-!#c>&6sf8!#c9%8O2!#c6~!#c60!$;K9!$DgB!#G='74!$:k$6!}s6!#DTQt!#5Y|!#84-2!#6q,!#5V\73!#G8G!$?U,!t-R!#61G!#7q'!#bX{!s+$]i2c4__x!#6=$c!#6IY!#6O'!$>H$!$=|,6!$=|'!#6k+:!$=-$!#ay%!$<t&uf?O2Q6\!sN,8O2Q1?f8!$=[$Q!#aG~!s+$c!#7:e!#GB&!#`w/Af|!#GK-!#`u&rfsftfxO!#78$!#`u~2d3CfP!s3$d!#`u-!#`k8!sN$bQ1AfgO1fcO6!#`p,!#[\<Q2y!#`a$78!#\f,Q!#`o'g037Ffffi!%5l%8!$|l/!#8o~!#8o5!#HQ5!#t~-4O2!#t{M!#Hd3f!#8V-!#u$E5Q6A!#8fH!%r9C!#8D:!%q&B!%2^11aO2O3S79Q!%q@-!#8O^!&I|^n!#JC^5D!#If^5_!#:Y0!$PhV!vd&!%&8+!%qF,!#7ka!#7QQ!%qa$!%q9$!&,Q$aO2!%q@&!#Fw$1>Q6Zf;O2Q7!#r$,6!sP%!#qt$7!#qt,7!&Jy+7:f8!&?C$!$LbK!#7DB!#72V!#q54w!$4/3!#7W'f@fafkfnfofpO!#6\$!#GR~8Q!'##$Q3FQ6yO3eg038gff!#5i%7!%3W~!%3W[!ya0!$x0Uj!|KC52!$dgXHQ4FQ!&gD'!t+<4!$c&Q!tCAQ!tC1!sSA!%TM$!#6Y$O!&M:2!'1^&S7;O2!&\9'!&JQ&!s$%!$yQS!~h&!w|3vQ20f3!~-%f1Q4YO2Q20f4!$Y\&?Q4Y!s<%!~&%4Y!#d-$OQ4XQ7!$Y;%!#Rb$!~=0!$yk7!}e%f!t$'1OQ3B!#3F$!%{+&5p!s<'!&I}-T!&I\'2!#D_-!sO%J!se:2h!sV,!s@$3BO2Q!&2v/O!&id$!#bg~!#bgWg011N!%~,&eO7Q!'2J$Q3FO2eg03Jk!%Po$3C!''s+Q!&7i~!&7iT!y|,!$?z~!$?z%!~lD!%'s/2O!%'sRQQ4i!$f>%!&CEjf0!&C:,!|j+!&~D%!&C5A\!}M$W!{/+O!%@n+fy!%@e~!%@e^!}h'!&Ug$!$zQ$1K!{E%30!#Jd%32!'4+,5e!s?5Q78!s@$g03:KS7<ff!'P%%3DQ3Ef5O6Q37Q3F!'9s&eQ!sJ$!'NA-!sP%4!sP+!'9v/!sV'!#N~'!$`-$Ef3!sV,!sB,!sV,!'KS3!s\%2!s\,!':&4eQ2sQ7<!%CC/}!se,5zf2f0O1!$&k%Z!':?$Q!$cV/!':@1eOCi2e3Hl'!w:$ei2f6Mmap_W!s6$fi2g!s6%!#OX$gi2h!s6%!#?s$hi2i!s6%Z!s6$ii2j!s6%!&{@$ji2k5Moutc!s5$ki2l3Mf!&v;$li2m3Mzs!s3$mi2n4Mou!&{V$ni2o4Min!&{s$oi2p4Mwin!s4$pi2q6Mcode!s`%qi2r5Mwork!s5$ri2s5Mlen!sD%si2t3Ms!tM%ti2u4Mrod!s4$ui2v3CSb!s3$vi2w5Csp4!&[D$wi2x3CP!u{%xi2y3CI!s3%yi2z3CI!v,%zi2{3CS!s@%{i2|3CS!s@%|i2}3CS!$4}$}i2~3CZ!sM%~i303CZOpB2130i313CZ!sM$31i323CZ!vx$32i333Cf!sZ$3!$,G$!u,%_i343Cf!sL%4i353Cf!wC$35i363Co!sY%6i373Co!t\$37i383Co!t5%8i393Co!sg%9i3:3Co!sg%:i3;7Cnofas!wN$3;i3<6Chook!vl$3<i3=5CTOT0!s5$=i3>6Cflush!s6$>i3?3CW!~M$3?i3@3CP!sP%@i3A3CI!s3%Ai3B2C!tN%Bi3C3CZ!tu%Ci3D3Cs!xd$3Di3E4Cre!tX%Ei3F5Hout'pB013Fi3G5Hp!s5'Gi3H4Hput!s4$Hi3I2HM!s2$Ii3J1!s1%Ji3K2r!sW%Ki3L1r!s1$Li3M1c!s1$!sN$2`o").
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac mod_side :=
  match goal with
  | |- 0 <= _ mod ?m => apply (proj1 (Z.mod_pos_bound _ m ltac:(lia)))
  | |- _ mod ?m < _ => eapply Z.lt_le_trans; [apply (proj2 (Z.mod_pos_bound _ m ltac:(lia))) | lia]
  | |- 0 <= _ mod ?m < _ => split; [apply (proj1 (Z.mod_pos_bound _ m ltac:(lia))) | eapply Z.lt_le_trans; [apply (proj2 (Z.mod_pos_bound _ m ltac:(lia))) | lia]]
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
End FXG.
Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
    ltac2:(KReplay.run1z (kr_t_InflArmLib6p ()) [] "#0C;p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g01Gbg002]g01ICg0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15!sY%;O1S1<pB1!t=$=Q1=g01J\p,1vg01KjS1>f4f3f2O3f1O3g00<lS1?g006AS1@g006]S1Ag01M@S1Bf3O1O2Q1@Q!s2%g01NXS1Cp,1vO1O2O2g03VIg03WQ!s|%Q1:g02VXS1Dg00=cS1EQ1<f5f0O1g00i0S1FQ!tu%GO3O1Q1DQ!sI'1O1Q!s<%!u7%i201xpB1120g01\kp,1vp,1CO2g01^9g01<oS1Hg01>1S1I!tc%g01_:Q!w$$;:S1J!vw$!vo&KO1S1Lg0095S1M!s=$g01_]g01`9Q1LQ!s;&O2dO3O2!sD$2o!tE,Q1?Q!vC$7;S1NQ1Ng014<g015MS1O!te$6^S1P!s0$81S1Q!vG'Q!w&$=GS1RQ!s<'g008XS1S!tD$!ts,T!s6$J!s%1!sB&UO1S1VO1S1WO1S1XO1S1YO2S1ZO2Q1Eg0046S1[g00>=S1\!t9+!sy$!y[$]O2S1^Q1AO3S1_O2S1`O2g00;_!u]2RQ1Ag009mS1a!u<-!s?$NQ!s:'!u2'!s%+UO1!ty%bO1S1cO1S1dO2S1eQ!tr&Q1[Q1\!sg1!{J$fO2S1g!th$O2S1h!vc$`\!te9OYS1i!te'S1j!th-i!th7J!s/'!t`$k!ts%!ty'lO2S1m!to3!sn+!vQ$n!vQ&oO2S1p!tj$ah!tj9AfS1q!tj,r!tj-q!zb+ARS1s!vv,ZO2S1t!yv%!u0$!~Z$uQ!sJ/R!s4+Q1SQ!y>&!xv$vO2S1wO2S1xO2S1yO2S1z!tr$c5!tr9GIS1{!tr,|!tr-!s=&Q!~D,S1}!v;&!tm%A!sB-!s\$!s4&Q1wO2O2S1~O2S20!tO$dB!tO2@!tO$1R@S21!t/+2!yq-!s='g01eOS23!sK,4!tT$g009SS25!sX$!wt$!sJ'!wi%26!s='1!s=-!tL&!ux&!sY+O2Q1@!sg-!vv+!},%KO1S27O1S28O1S29O2S2:O2!vj-!t4+!yR/!tH,]O2S2;!tP&!v;$2<O2S2=!v;$f\!v;9?dS2>!to0!s4&!{;'!~p+2?!#7,&1gl!ss9i;S2@!wu/!s4'!ud-!uT$AO2S2B!st&jJ!st2!sw+0PeS2!xn0!s4'Q!sd%!sU2R2S2D!sU0D!sU5!sR&S?S2E!sR0E!sR0!tk&kZ!tk,g00\DS2Fg01l!#8p0n9S2G!#3o,d!s<$oG!uO-2G!~F-lO2g020U!uo/!xQ$!};,S2H!sZ$!}~&!s@-!#:P$g021c!sf5!|X,2I!sf$!|r5!sf+31!tn1!yb+!zq,g024?!ua/25NS2Jg01;hS2KQ2K!#8G,OO2S2LQ1PO2S2M!~@$O!s4&!#7m-dO4g026P!tK/JQ2MQ2!#6Q-l!sL$7!#8z-2H!sO-!v644!uN+8n!s[/I!s[-!v'4!s[,:=!t^7!v154g02;L!sR1!uR-!u84<[!sR>!u;5g02=j!sX>!u85g02?9!sX=!u89@Hp!vv3!u/-!v|@AWp!v|3!sa0!w&>Bf!tv2!s^-!tv9D5!sX2!tg3!v0:EDp!uV4!sa4!tA6!ty+FSp!u\4!t83!sg@Gb!sg-1@!|5-!#8G,!#8:$OO1S2!|5$Q!|q$I1!sa2mQ2M!s@$JBp,1vQ1>fYfXfWO3fVfT!ug$KPS2RfVO1g02Lc!sL'ZfYfXO3S2SfWfUO4g01OeS2TfW!wB+g01Q5!yH,!#;p-Ug01SMS2Vg02N0S2WQ2S!sW$ThS2X!sN'!tM$OE!tA'[fZfYO3S2YfXfV!sC$PTS2Zg00?`S2[fX!#AqBKO1S2\O1S2]!#Ao'2^O2S2_Q1Tg00@hS2`Q2`g00AGS2a!sH%b!#DO32Q!sm%cO1S2dO1S2eO1S2f!sV%gg02QXS2hQ1[g01WDS2iQ2WQ2Y!tB$2O7g02Rk!uN'\f[fZO3S2jfYfWO4Q2ZQ2[fY!uDC!s+$2?O1S2kO1S2lO1S2m!#DB,2nO2S2oQ1TQ!u:81J!#C%$2pO1S2q!sZ%rO1S2s!s2%tQ!u:'X]S2u!u:$j!u:-T:!u:']f\f[O3S2vfZfX!u:+Z!u:E!wQ,!u+'wO2S2xQ1uQ!wR$Q2bO1S2yO1S2z!sj-J!s/0!#@o${!sr3|!u8+Z6S2}!u8$v!u8-UJ!u8'^f]f\O3f[fYO4Q1DQ26O1S2~!u@&!#AF-!#Mv$!ti$a!}Y-!t9+[PS30Q2WQ1>f_f^f]O3S31!tD'!}~+W!sw$Q31f\fZ!vQ+\!#3U,!t72!#3e+!t7%2X>S32g02YXS33Q!t1,g02Zm!uO'`f_f^O3S34f]f[!t6+]!#3|,!t63Bg02\;S35Q34O1!t?-]PS36Q33!s>&!t:&^!{1+af`f_O3S37f^f\O4g0054S38p,1vf^!s_$7O1O3g02`8!s['bfaf`O3f_f]O4g010>S39!sX$_O2g02a!~`+cfbfaO3S3:f`f^!t,$>]S3;Q2[f`Q1NQ2LQ1MQ!}C$3<O2S3=!yZ'!s%%zO1S3>O1S3?O1S3@O1S3Ag02bTS3BQ35Q3:!uN$5g02cl!tE'dfcfbO3faf_O4g02e<S3Cfa!#=_$!uC$fA!sR'efdfcO3fbf`O4Q3Cfb!#@-/3g02gQ!sS'ffefdO3fcfa!sS%c!#={/3g02ha!sS'gfffeO3fdfb!sS%!#=J63g02j1!sY'hfgffO3fefcO4Q2~Q3Cff!#9R53!zR%Q1[Q1[Q25Q1@!#B^0MQ1kO1S3DO2S3Ef!#YE&Nf1f0O2Q2KQ3E!#3g22!sX$FO1S3GO1S3H!}H$3IO2S3JO2O2S3K!t@$?Q1@f3!so$1Rf0Q1Nf3f!#GN'3XkS3Lg01D5S3Mg019US3N!ty%O2S3Og01:5S3P!u4&3JQ3I!y1$_VS3QQ3OO1S3RO3S3Sf1O2S3TQ!#N6%@Q3Jf2!tE%2Q1N!sb&2S3UO2O2Q3LQ3Rf!#H|$B_S3Vf0!s^,3!s^%3Q!sS%g00]DS3W!#MM13XQ22!#P~&!s7$Y!s4&2;!#GV&!#^#%3ZQ3W!w:-!sT$[!sb'!#Y{+!sh+1^!sh3\g00[\S3]Q1TQ1YO2S3^!#I5&TO2S3_!sa'Y!#IN+Z!sl'S3`!s/'a!sN'!s\$bQ2Fg00\`S3c!t$%f!yJ$0000i212HapB0121S3dQ!sS$!sd'ZO2S3e!tr+!sI$fQ!tm%2PO2S3gQ!tb+2P!tb+2Q!tb,h!s/'i!t&&!tR%2P!tR,!tL'j!tL02QO2S3k!tL1l!tL'9O2S3m!tL-9!tL,:!vv3n!tI19!tI5o!tI1!sh/!sF$p!tF'AO2S3q!tF-A!tF,B!ul,r!s/'s!tI1A!tI5t!tI1BO2S3u!tL1v!tL&1vO2S3w!tL,1v!xv,w!tL,x!s/'y!tL01v!tL5z!x`1wO2S3{!tL1|!{>$!#\x/3}!sW'i!{>6n!wF3~!sh$!#6E'fO2S40!sT'!#`g,!s7%f!s1,g!sp241p-0!s%/!#3;%!s%23Mg00`6S42g01DUS43g01EAS44!#=w$EjS45!sO$AO2Q!s<$Q!s7&>O2S46!s4&2zO2S47O3O3g01FSS48O2Q3MQ42Q43!s_1@O2S49!s:1?O2Q!se%Q!s`%QQ42O1!sv%04TS4:!s7$g00n^S4;!sa$!s+,g00o<S4<Q1[O1f7!s;+`bS4=Q1[f5O2S4>f4Q!sJ&O4O4!sN'Q!s^2Q!sY%7O2f7!sV/!sX/!s^02!s^06O2S4?!sa1f1!sC&3O2S4@O4O4g00a@S4A!sJ$g00a^S4Bg00bBS4C!s;'bmS4Dg00cLS4EQ4Eg00clS4Fg00dLS4GQ!sQ&Q4DQ!sG$Q!sB$e0S4H!sB;TS4I!xK%G?S4J!u/$J!vM%gIS4!#:H$!#]H%2S4Lg00f?S4M!wn$DO2S4NO3S4OQ!s9&IO2S4PO3S4Qg00iRS4RQ!sl%2{O2S4S!ub$glS4TO7Q!tf9Q!ta$Q4Sg00fbS4Ug00j9S4V!s<$QQ4PO3O4Q4TO7O7Q1FQ4EO1Q4B!sr9!v58!tHB!u#%cO2S4WQ4RQ4S!t>&!u$CQ4UQ!tv&W!sm']O2O3S4X!u%Kg00oZS4Y!u-VO!t{$W!t{IX!sS$Q!vh~[!y+&1AO2S4ZQ!xz,kO2!tF&S4[g00hLS4\!sn7f9O6S4]!tlzZ!wv$!{K%U!ta-^Q!t\::O6S4_!t\~!t\'K!t\-`!t\;;O6S4a!t\zV!s+-!x4%!#SO4!s%8!#TT'J!#TT$4bO1S4cO1S4d!#Q^0!s$1S4eO2Q4NO3!~@$S4f!yG$L!u~+g!u~;<O6S4h!u~/!sN9=O6S4iO8!s$/g00j!sT-FO2S4jg00k>f0f2g00^5S4kg00l0S4lg00lPS4mO2Q1EQ!s6$m0f0f2O2Q4mO3dg00m\!{Z%f1O3O4S4ni224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__p!t0%<i2=4__p!t0%=i2>4__p!t0%>i2?4__p!t0%?i2@4__p!t0%@!#?9G!#JV$2KQ2Kf0!#9$%o!#8u%pf6!#Jk$6Q1NQ4p!s=$!#ml+f5f7!sF%7Q1Nf5f6!sD&!#Ng&f2!sw&q!so%@Q1Nf6!s[$2KQ4q!t5&r!#ng/!#=$$sf:O!#rf+!s:%tf<!s:%4tf>!sX,N!tk$e!t9$!sx&u!sW%vf@O2fB!#BH-!s+D125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@f0Q3VQ1`Q1hQ1pQ2=fCfEfF!#NB,!#EL'!#Dk'!#M_%f?fBfDfqftfufvOCi2A7__arith!z<$Ai2B7__sat48!s7$Bi2C!s7&9!s7$Ci2D!s7%50!s7$Di2E!s7&1!s7$Ei2F!s7&2!s7$Fi2G!s7&3!s7$Gi2H!s7&4!s7$Hi2I!s7&5!s7$Ii2J!s7&6!s7$Ji2K!s7&7!s7$Ki2L!s7&!tx%Li2M!s7&!tx%Mi2N!s7%6!tx%Ni2O!s7&!tx%Oi2P3Hin!{7$Pf0O1!#R[%3O2f0!s<,n21010!s#$21100!s3%i2Q1H!sK$QQ1DQ3TO1ei2R2Hx!s;$R!s+$0g03Z4Q3Sf2f1O3S4we!s>$1i2S1!tG%Si2T1!#PZ$T!|E&3KQ4w!yK-S!s+$Tg02k!#Yi'jfifhO3S4xffQ1:!zn%g02lOg01<ES4yQ19f0O2S4z!#L]$4zg02m_!#Tf$2noS4{Q1<fi!$13$<!$1B%0Q1GO3i2U1o!tb$UfB!#X>$fhf1O1fef!vD%SQ!t0%1O2O2S4|!#V]-!sA&!s?$}!tK&}Q!#V^-Q!s>$!#VZ/!s[&3O2S4~!s[&~!s[&!#3p5!#Jn72bO2S50!s:1!#`n$O2!s6'aO2S51O3S52!#K%3Q!#Jz%!#IL1!#I%&2O2S53O4Q!#Hz%!#<ao!#HM+!#>E&3O2S54Q4NO3S55!#;^$56!#;^/!#;3:4O6S5!#C]]!s|95O6S58!u>BLQ4U!#>s6!#>X,!#i=+!#^s$mO1O1S59!#>Y95:!#AF'!#@}yfQ4RQ54!#?S&5;!ux;6O6S5<!#?SD7O6S5=!#?K$Q4jQ4npB212!#5h$!#5]$!#<E$!#<=$!#=?$<!#<s$!#<k$!#<c$!#<R6!|?$4pf1O2!#`W$?f4!#`\$5!$-`+@Q4uf2O2f6O2f8!#:+E!#9f5!#9`+@!#D-E8O1S5>!x/7!~9&5O2S5?!~9%5?!~9$Q5?!#:;+1f4ffO!#7d$A!#7;2Q4~!#7<F!#77+4|O1eO2O6!#75-Q2RffO1e!s-'g03[?Q2[Q3Sfgff!#wl,3CFg03DUQ2VfjQ!#wE+S5@Q2U!#Za+3g03EbS5Af?g03Fofcf0!#<p+5AQ3^Q3aQ3dQ3fQ3}Q3~!x5&!#3z%!#3x153f1!#V++S5B!#3qC!#P8VV!t9$6!#IW&N!#S[$3!#Na+1!$?{%2S5C!{{+D!s|HC!~Z'lO2S5E!s|%56!sl+FO7S5G!|N,!u6V55!sz$!th,HQ5FO7!|xI!wE&!#Du$!#EP$1NQ3D!#Cd$5IO2f!un$J!#E%%!$2}$S5KQ4pO2O2S5L!#EZ+1!#EZ$5M!#8i$N!sZ&2!sZ$Q2KQ5M!s~&OO2!#dM/!}1&!yC/!{o+TO3S5P!{n%i2V6__sat!#@S$Vi2W!s6%!#@R$Wi2X!s6%!ug%X!tj&3E!#bD-!#FH%!zT,O2S5QQ!#nP$eO3Q3[Q3\!zi1gQ3iQ3jQ3lQ3qQ3sQ3tQ3vQ3wQ3yQ3zQ3|!{5&40Q41f!#d`$bf4f0f1O!#Jm$TS5RQ3bQ3{!#@O$S5Sf5Q4kg00^Og00_5Q!#k5%O2Q3_eS5TO1S5UQ3xfe!sv&9!sv1V!sv$u!sv'Wf:Q!s[%XQ3rfh!s[&>!s[1Y!s[$k!s['Zf?!s[&[Q3hfk!s[&C!s[1\!s[$e!s[']fD!s[&^Q3`!#74%!}z4=Q1[!yU%_!#>bwZQ4U!#:F-!#Us;3O6S5aO7S5b!|y,!t%C!#;I/c!|]H<S5d!#:9&!#Mf&0!|Q'e!#N3%!s3$f!{c4<S5gf0Q1p!zX+fvO3S5!#KR%!s+$K!s+$Ji2Y2z!s>%Y!s+$I!s+$H!s8-G!s+$F!s8-E!s+$D!s8-B!s+$C!s>-E!s\-G!sz-!t-%J!s+$!tR%L!|3k5RQ5SQ!{L-5VQ5WQ!{$-5YQ5ZQ!z\-5\Q5]Q!z8'!z;:!z1\5a!#[j]54Q5EO3S5iQ4Ug00n;S5jQ!#[}+TO2S5kQ11Q1XO1O3S5l!#F9&57O7O7S5m!z`I5i!z`$!t'$5kQ19O3S5n!#DF&!zkH!s+$=!#B+,?f1!zv'Nf0!#7\$1Z!#B6$O2S5oQ1@Q5K!#tT,!z~/!#Ah$f0Q1oQ1j!{+/4S5!#Z}$!{+0!s+$!z~~!z~B1@Q5Q!uA$eO>Q2T!#@~,Q2UQ5@O4e!s=52VQ2WQ4xO1S5q!#A?,O4eg03\NS5r!#Aw,2_!$67%2g!$/f$Q2ifjO1O2fcf0Q2_g0330S5s!sM$gO2S5t!#AYK!#ADD!#??g!#@W12^O2S5uO3S5vO!#jzG!sf%vg032MS5w!zo&!st&gO2O3S5x!#AO1!#@MQ!#?k'5M!#?W$!tt%y!#>''5yQ5tO2Q!#?_:Q!#?G&!s+$V!s+$W!s+$X!#>Nl!#5A`!#<M4!#G>$!xs,!x:@k!v~$k!wy+!vz9!vM$TQ1T!#J|$!}i~!}iYg007XS5zQ2bO1!tu$eS5{!#:&~!#:&OQ!#:#W!#?{P!#9_+!};$|!#8AP!tr%!#?r&!#IH$!|;%}!#7z6Q!#?e6!s+$!#?_~!#?_~!#?_~!#?_I!#=yJ!xX&|Q!#5u'!#=v`!#=V$1NQ5}!#5d$!#=^>Q!#=I~!#=IXf>O?!$EP%!#<I8Q5q!$E#$eQ!#<u0!$L-&!$KT&Q2u!#<u-oQ!#<p%tO2S5~!#<p~!#<pfnO2S60O3S61!#<pM61Q!#<k2tO2O3S62!#<kr!to$3!#<k'63Q5~!#<k[!#8,~!#8,~!#8,b!xP%4!#8,e!wU$5!#8,~!#8,~!#8,~!#8,~!#8,I64Q!}7+!#8,i65!|~%!#8,~!#8,v=!#8,-!#7Y5!#8,;!$[/$zQ!$ZI&Q2}!#8,-xQ5s!sH$|O2S66!#8,~!#8,fwO2S67O3S68!#8,N8!#8,%!#Vh%uO2S69!sz'|!#88$:!#88r!tz$;!#88+;Q66!#M}~!#M}~!#M}f69Q4RQ69!#M}Fu!wk$!#M}~!#M}[Q5zQ2zO1!tp$e!#<n~!#<n~!#<na!}9$<!#<ne!|3$=!#<n~!#<n~!#<n~!#<n~!#<nJ<Q!#5m'!#<nj=!#5\$!#<n~!#<nv<!#<n-!#<B5!#<n,2~!#<q+hfg!$o?JQ30fkO1O2fdf!$z?,5s!s^,!%3V+3XQ3Z!zG1mQ3nQ3oQ3p!#:0%!#~xA@O4!#~pY!#}uLL!#<B3!#>RB5H!t&J!#=g/!%B0&S6>!tC$!tE4S6?!$0+M7S6@!vc,25Q!#}y+!$HP$p!$DN&!#}^,!wo,f3!sE$!#>#:!s+$7S6Af0!xq-1!#}q4!$@A$!#>N5i2Z!#}`$!u7%Zi2[!s6%!sX%[!#>ngc!#4X2f!#4X2i!#4X2l!#>np>Q4RQ6>!#>nF!|0&!xw+!#>x6S6!~a%!#>{~!#>{G!$>e%!t}-S6Ce!~2'!x#A!~D-!x3F!#xNscQ5!$U^-!#~9J!#~6,@!#~6,Q!#~%6f0Q2=!{v+fkO!sv%A!wFe!s+$M!s+$N!s+$O!w:z!ue'!#MMV!w@;7!#|haCO3Q4UQ!#|B,8!#760!smIw!}P&5C!#6d'!#>X&S6D!$?hTS6E!$?Y1f!%Hu+!$05$!#|U$!#6R$!#7+%!#6k-!$TZ%B!#6i;!#?<%S6Ff0Q2<Q22!#6u4fkO!$Ov$!y}xf<f0O1O?i2\3Hw!$NK$\Q!%-z'!#>aN!%-u%kfjfiO3O1O!%-r,eg035>S6G!%;j,AO2g035^S6H!%JY&!sB-3S6IQ1DQ6IO1S6JO2Q6HQ6IQ6J!ti&h!%/TJQ32!#@L$O7f0Q6IQ4{!t;$AQ1[!sr&j!sr<f0!sk,m!sk%i2]1z!vG$]g036>S6KQ2[fi!t^=!sh+l!#6P$LO6!tr+f0O6i2^2E!$C<$^f0O1Q6J!#C-+j!t$?!u`+6Lfff3!sO,!#Bz,!%Hs+fR!#<kee!#<k2h!#<k2k!#<k2n!#JE7!#8Psa!#4Pq!#Ul$!$8\'!#4E%!#9Z-`!#K9OB012>!$L70!$11$f!$_P'uf0!#3W&!$JA$!$9/$!#KU:!s+$>f0Q1xQ1tQ1r!ym,x!#3</!#Kp~!#KpKO1Q2JQ3JQ5I!%IC6!zT1!z<-6@Q6Af0!~}-!sc+!#Eh&5!#Eh/!#Eb%!s+$Z!s+$[i2_3Cf!tc%_!#E[g!{n[!#Cq~!#CqG6CeS6M!~h~!~hNQ5dQ!$A6$z!xD+fx!#B6/!#YU~!#YU~!#YU2!vLg6EQ6Ff0Q1y!~J/!vX/!~S~!~SYf=O?!#:x+i2`1si2a1en200112`00021012a1112Si2b2s!#M7$b!#W{'!#=~LQ33!$=;$6N!#XA&6GQ1Bfh!#?W%Q!#?R+!s;+3S6OQ1DQ6OO1!sH2i!sH+P!sH$PO1!#?d+!%G&<fj!tb,6!#?b,!s~+j!s~+Q!#?t8!t&:!#?t+6!#?t&!#?o$Q!#?j'!td;!s^+!#?j%RO6Q1Bfk!#?h$!#?b,1DQ6QO1!#?g1!uc>kO1Q6R!#?e$!sM'!#?e-B!#\&%Q!#LA|!#Hv0!s%-!$j?29Q!$ifE!%4@56Q4?O4f2!$]++f1!%4S/4O2S6Sf3Q4>O4!#]UCg030!#t#VCg033MQ4Z!#\+&6!#M;+!$SgP[!$S::8O6S6T!$h0\^Q!%-%^`Q!%,1^gQ!%+9{!$Uo$C!#x$G5C!#Df/!#D_1!s$,!#a'L!s+$8!s+$9!s+$:!#E/5B!$jI:!s%/EQ1[f!#4'$Q3V!#E-$Q1?Q4s!%#P$?Q4tf9O2S6U!s3&;O2S6V!s3$vf=O2S6W!sW%Q1@f6f5O2O2Q4t!#Ey'!s+A!#bI1!s+$!$~;4!$kM8!$~+,!$}~FQ1BfzO!%R@+f?fmfpfqfrfvO@!w1$!#SYw!#Fe/!%g/4!#Fe:!ww3!$x&8y!%Dd'50Q51!%Cg5!#4|76S!#4j2!#k&~!#k&&!$jd$4O2S6X!#k5=!#OLP<!tLBLQ4RQ6!%>i56?!}'\<!wc3!#k?03!#k?+1?f5!%W;$4O!%0w+4qf!$;^'f3!#[i-!sL%!%0o$!|9L<f!%L1'BfqO1O2!&#j,!s8$!z7-!#M9'fmO!%+e$!#M;=c3Cf!$'r$cO3Q!#JD~!#JDW20!uO+fw!#JD~!#JD~!#JD~!#YT/!#AON6!#AOR?!%Ob-f2Q4>!#3^L!~896T!#gn`!#wy$!#gn-4]!%%b{!%E?-5!%E?+6YQ!%FZ~!%FZ&2?!tA-Z!#A+|f!#6J/Q!%DO0!t6Qi!#AjF!%1H'!#7]-D!#Ah~2!#QS$@i2d4__p!sd%d!|QH1?f6!#l~-2!#l~&7O2O2Q6UQ6VQ6WQ1?f!%Bj%6!#m?,5!#8T-6!#m?4!#Aws!s+$@!s+$d!#96,p+01D!#99$!#B=&1~Q1|!#B7?!#9c+!se&!#7=,fyfzf{p+01@O!#7B$!$/S~!$/SU!xQ$^!%/d$!#W&6!sP$!#V|,!#RY<Q35!#Vm%[!#Sh,Q!#V{'g03]\!$F,%fif8!%/=$!&/-,!#8x-40Q41!yq&!#wBU!#C2b!$-+$dO!$Ul2S6\!$/AG6\!%,RT!%,5-d!$-;:!s@$!%+h>!%Hn3U!#>X/!$EE1O7Q!%yK%fQ6NO3e!}y$[!%`O$9>Q3OQ!%ro&f1f0O4g01:UO3S6]Q!%x}$jQ1NQ!%ty$S6^Q3A!%7@$Q1HQ!&M[,?>S6_Q1L!%t=&S6`O5!u7-Ui2e1r!s1$eS6aQ1?!t,&g!t,%!z,$!%8e&4bO1S6bO1O1S6cO1S6dO2S6eQ3A!&@j'O5!sj83HO1S6fO2S6gQ3!%ik,5!tA>!&%D$S6hO1S6iO2S6jQ3Ag01A4!tc'!%?o-!s8%XO1S6k!%:U2S6l!t9:2rO1S6mO2S6n!th$M!%@a0!t0'!sz7o!u5;!vG$pO2S6q!v;$K!#dT,uO2S6r!vF;GO1S6sO2S6t!t\$!&,T=!s%-4c!tk3!#_E$u!uk;dO1S6vO2S6w!to&!&Es/K!se%x!uV;7O1S6yO2S6z!tt62fO1S6{O2S6|!u^;FO1S6}O2S6~!tO$!vi9]O2S70!sG$!tZ9fO2S71!vHC5O1S72!w~+73O2S74O5!st3AO2S75!st=JQ!sl,O2S76O5!|e%!s$3S77Q1?Q6aQ7!%n-$!#3s$!}s+lQ!}i%!}D3!}?%!u^,jQ!|l=jQ!|Y=jQ!|9$Q!{\1jQ!{I%!zv1jQ!zc%!zR1jQ!z?%!yY1jQ!yF%!y01jQ!xu%!x\1jQ!xI7jQ!x>7jQ!x3%!w[-jQ!wP%!w'=!se,k!vE4S78!sE0!vH<k!vH8k!vH8k!vH8k!vH8k!vH8k!vH8k!vH8k!vH8k!vH5k!vHBS79Q!#9T&!zA,n!zAD78Q79O2O2f0!sZ&m!zM>n!w'>n!w'8n!w'8n!w'8n!w'8n!w'8n!w'8n!w'8n!w'8n!w'5n!w'B!sc,o!v#4S7:!sE0!v&6o!v&8o!v&8o!v&8o!v&8o!v&8o!v&8o!v&8o!v&5o!v&@S7;Q!z,5r!#5HIo!yy87:Q7;!t,%!zK+q!z/>r!w'8r!w'8r!w'8r!w'8r!w'8r!w'8r!w'8r!w'8r!w'5r!w'@!sa,s!ua-S7<!s?0!ud6s!ud8s!ud8s!ud8s!ud8s!ud8s!ud8s!ud5s!ud>S7=Q!yg5v!ygJs!#4b=s!yY87<Q7=!tK'!z,+u!yi8v!w'8v!w'8v!w'8v!w'8v!w'8v!w'8v!w'8v!w'5v!w'>!s_,w!uI-S7>!s?0!uL6w!uL8w!uL8w!uL8w!uL8w!uL8w!uL5w!uL<S7!&cI$!yO1z!yOJw!yO>w!#4&=w!y?27>Q7?!tc,!yg+y!yQ8z!w'8z!w'8z!w'8z!w'8z!w'8z!w'8z!w'5z!w'<!s],{!u1-S7@!s?0!u46{!u48{!u48{!u48{!u48{!u45{!u4:S7AQ!y75~!y7J{!y7>{!y7>{!#3P7{!x}27@Q7A!t{/!yO+}!y98~!w'8~!w'8~!w'8~!w'8~!w'8~!w'5~!w':!s[+p+01@!tt-S7B!sB3!tz5!s?&!t}5!s?&!u$5!s?%!u'6!s?&!u-2!s<&!u16S7CQ!y44p+01C!y7I!tp&!y:;!sE&!y=;!sE&!y@5!s?&!#3B4!s?&!y207BQ7C!wT/!y^,p+01B!yK7!uY&!wR9C!wR;C!wR;C!wR;C!wR8C!wR8!s_0D!tk-S7D!sB3!tn9D!tn;D!tn;D!tn8D!tn6S7EQ!y@8G!y@MD!y@AD!y@AD!y@;D!y@;D!#3L6!s?&!y&07DQ7E!yY1!y[1F!yB;G!wR;G!wR;G!wR;G!wR8G!wR6!s]0H!tP-S7F!sB3!tS9H!tS;H!tS8H!tS4S7G!x}9K!x}MH!x}AH!x}AH!x};H!x};H!x};H!#3%:H!xe27FQ7G!y>3!y@1J!y#;K!wR;K!wR;K!wR8K!wR4!s[0L!t5-S7H!sB2!t8:L!t88L!t82S7I!xb9O!xbML!xbAL!xbAL!xb;L!xb;L!xb;L!xb;L!~I;L!xH27HQ7I!x{5!x}1N!xd;O!wR;O!wR8O!wR2!sY0P!sr-S7J!sB3!su6P!su0S7K!xG9S!xGMP!xGAP!xGAP!xG;P!xG;P!xG;P!xG;P!xG;P!}i;P!x'27JQ7K!x`7!xb1R!xI;S!wR8S!wR0!sW0T!sW-S7L!s?0!sZ+S7M!x+9W!x+MT!x+AT!x+AT!x+;T!x+;T!x+;T!x+;T!x+;T!x+;T!}1;T!wf27LQ7M!xE9!xG1V!x-8W!wR0Ng00YMS7O!wW6Z!wWMW!#l]5P!sH3!#eZ3Q!sH3!#^u,R!sB3!#XP,S!sB3!#RC,T!sB3!#LK,U!sB3!#F2,V!sB3!#@4,W!sB3!#:Q,X!sB2!#51-Y!sB3!|+-ZQ7NO2S7[O2S7\O2S7]O2S7^O2S7_O2S7`O2S7aO2S7bO2S7cO2S7dO2!wn+f`f2f1f0O3!t1,[!wx-Q25Q1E!$$E-!$-#'!#v='!&UK&S7eO4S7f!$$p+3f2O4S7gO3!sn7f!si&6c!sd%hO4S7iQ!sU;MQ2pO1S7jQ1MQ59O1S7kO4S7l!sX?qO1S7mQ3IO4S7n!sP>1J!t,&oO1S7p!#ya/28!#yY+qO4S7r!tA?cO1S7s!uR'h!s]%tO4S7u!s]?]O1S7vQ2^O4S7w!sP?{O1S7xQ6{O4S7y!sP;29!u:07o!u:,zO4S7{!s_;6}!t4$sO1S7|O4S7}!t[?lO1S7~Q73O4S80!sP>6bO1S8!yM$5>O1S82O4S83!sX>4cO1S84!u=01V!u=+85O4S86!sg%3V!#4z:Q!$tj$85!$LR/1fO!&VZ$O2f1!tJ&!zx/4f!uG$7O3g01C<S88Q3OQ1[!tr$!&};%Q1[f0f0i2f1p!$7R%f00012012]12]pB012aS89!t$05f4O4S8:f0O!'L9&7ef4O3Q!t2=1!t,?;!t,06f!v5$<f1!t,+1!$=]'3!s827!s8+7ef!ub&YS8=!s8%!sP$!v['0!v[+0!v[/!tS$US8>!%9hD!$ChVMQ1[Q85O2S8?Q4R!s7&7eO2S8@!$^+G!$99$8@!$99&fO2S8A!$9<$4N!$CV+!%;&;!uw&!tC$!ux%!v9$!yV-!%;8%f8!$hy'Q!s+%f0O!&=X$!s0-i2g1E!sE$gf0O1!{`,7iQ87!{q/7l!s73n!s73r!s73u!s73w!s73y!s73{!s73}!s7280!s733!s736!s7%!};>!u]0:!u]3:!u]3:!u]3:!u]3:!u]3:!u]3:!u]3:!u]3:!u]3:!u]3:!u]3:!u]>!|;,5!|;+5!y@1!u{-<!~P/89Q7i!}{,7f6O4S8B!#3&-h!}v$!sX,;!sX08f7O4S8C!~U/ff8!~P,ff9!~K,h!s3$!~F&hQ!}tz!}i0hO2S8D!}iODQ!}^Yh!}^,h!}^8:!}^G!}Y8l!w}%!zi0<!zi3<!zi3<!zi3<!zi3<!zi3<!zi3<!zi3<!zi3<!zi3<!zi?!uJ0B!uJ3B!uJ3B!uJ3B!uJ3B!uJ3B!uJ3B!uJ3B!uJ3B!uJ3B!uJ3B!uJ<!}3,7!}3+7!}39lQ8C!}33l!|Y,9f8O4S8E!}3/k!|Y$!}30!sX-:f9O4S8F!}3-7jf:!|~,jf;!s3,k!s3$!}3&k!}3~!}3,kO2S8G!}3OG!}3Zk!}3,k!}38<!}3\n!w}%!zV0C!zV3C!zV3C!zV3C!zV3C!zV3C!zV3C!zV3C!zV3C!zV=!u70E!u73E!u73E!u73E!u73E!u73E!u73E!u73E!u73E!u73E!u7:!|e,9!|e+9!|e9nQ8F!|e3n!|3,;f:O4S8H!|e-3I!|3$!|e0!sX-<f;O4S8I!|e/mf<!|X,mf=!s3+3I!s3$!|e%3I!|e~4RQ4P!|ZN4P!|ZY3I!|Z+3I!|Z8>!|Z\r!wr%!z80F!z83F!z83F!z83F!z83F!z83F!z83F!z83F!z8;!t|0H!t|3H!t|3H!t|3H!t|3H!t|3H!t|3H!t|3H!t|3H!t|8!|4,!%yl'f;!|49rQ8I!|43r!{Z,=f<O4S8J!#9s-qf<!|43!sX->f=O4S8K!|4/pf>!|4,pf?!s3,q!s3$!#9s%q!#9s~!#9s'qO2S8L!#9sNL!#9sYq!#9s+q!|?8@!|?\u!w}%!z00I!z03I!z03I!z03I!z03I!z03I!z03I!z09!ti0J!ti3J!ti3J!ti3J!ti3J!ti3J!ti3J!ti3J!ti6!{q,=!{q+=!{q9uQ8K!{q3u!{?,?f>O4S8M!{q/t!{?$!{q0!sX-@f?O4S8N!{q/sf@!{d,sfA!s3,t!s3$!{q&t!{q~!{q,tO2S8O!{qOO!{qZt!{q,t!{q8B!{q\w!w}%!yu0K!yu3K!yu3K!yu3K!yu3K!yu3K!yu7!tV0M!tV3M!tV3M!tV3M!tV3M!tV3M!tV3M!tV4!{K,?!{K+?!{K9wQ8N!{K3w!zq,Af@O4S8P!{K-2^!zq$!{K0!sX-BfAO4S8Q!{K/vfB!{>,vfC!s3+2^!s3$!{K%2^!{K~4RQ5u!{@N5u!{@Y2^!{@+2^!{@8D!{@\y!wr%!yW0N!yW3N!yW3N!yW3N!yW3N!yW5!tC0P!tC3P!tC3P!tC3P!tC3P!tC3P!tC2!zr,A!zr+A!zr9yQ8Q!zr3y!z@,CfBO4S8R!zr-6{!z@$!zr0!sX-DfCO4S8S!zr/xfD!zr,xfE!s3+6{!s3$!zr%6{!#7?~!#7?&6{O2S8T!#7?NT!z}Y6{!z}+6{!z}8F!z}\{!w}%!yO0Q!yO3Q!yO3Q!yO3Q!yO3!t00R!t03R!t03R!t03R!t03R!t00!zW,!+&Z&NfC!zW9{Q8S!zW3{!y},EfDO4S8U!#>p-z!y}$!zW0!sX-FfEO4S8V!zW-29fF!#6>+9fG!zd,z!s3$!#>p%z!#>p~!#>p'zO2S8W!zWOW!#>pYz!#>p+z!zW8H!zW\}!w}%!y<0S!y<3S!y<3S!y<1!su0U!su3U!su3U!su3U!su-!z1,E!z1+E!z19}Q8V!z13}!yW,GfFO4S8X!z1/|fF!z13!sX-HfGO4S8Y!z1-6}fH!#5U+}fI!z1,|!s3$!z1&|!z1~!z1,|O2S8Z!z1OZ!z1Z|!z1,|!z18J!z1[80!w}%!y%0V!y%3V!y%/!sb0X!sb3X!sb3X!sb+!yc,G!yc+G!yc880Q8Y!yc280!y1,IfHO4S8[!yc/3!y1$!yc/!sX/JfIO4S8\!#<G-~fJ!yV,~fK!s3,3!s3$!yc&3!yc~!yc,3O2S8]!ycO]!ycZ!&ep+73!yc8L!yc\3!w}%!xn0Y!xn,!sO0[!sO3[!sO&!y=,!#`f'fI!y=93Q8\!y=33!xc,KfJO4S8^!y=-82!xc$!y=0!sX-LfKO4S8_!y=-81fL!y0+81fM!s3,2!s3$!y=%82!y=~!y=+82O2S8`!y=O`!y=Y82!y=+82!y=8N!y=\6!w}%!x[$!s<0^!s<$!xo,KO2S8!++x$NfK!tT,S8b!xu/6Q8_!xu36!xC,MfLO4!xr/5!x@$!xr0!sU-NfMO4!xo/4fN!xb,4fO!s3,5!s3$!xo&5!xo~4RQ8?!xdO?!xdZ!$&o'Q85!xd8P!xdR3V!x@0M!~1+M!t,1n!'Q6&0!s},n20!'QL;!sF91!sF31!sF~!sF~!sF~!sFd!x;,!#3%'f!#3$/g03_>S8c!%y-$p+01]p+01\!%={$f3O2S8dQ!%GV6Q!%GQ$4!#?P$p+01YfeQ8dQ5zQ3AO1S8!&blep+01X!%_E1!$H\$!%_H0p+01^!%_K1p+01a!%_N7!#3C$!%NpV!#\5\!'Tb'8fQ!'b~0!&nLb5Q5CO3S8g!#3z&58!%O=J!s+$!'DK4!$@p,1O2S8hf!#>P&!&mf%Q!'UN$O2f4!&FfB!%W]%N!yg&KO!z='JO2Q8bf!+Df+fH!&:]~!&:]Y3!{&~!{&`!%]y5!%gF27!%gFQ6S!%gF2@!%gF$!s9'S8i!|0Z8fQ!'gc0!%h4PYQ5=O7S8j!sg[ZQ6!}2$k!%tpZ;Q4]O7S8l!sg,!#=p?ZQ4RQ!}I+!%d:_!%~pO?Q8hf4!#Hg%RQ1Af4O2S8m!'~i$?Q8mf8!#I,'4uf3O2!'~R$!&ok%Q2Kf4Q3DO2!%~d$!~;+!s+5!%uB=!~Y%!s+$!%~I58b!%c/4!~f0p+01lp+01mp+01nO<!vD$!%s;~!%s;~!%s;7!~s~!~sA6!~|-!&#q?!~J\!%~+C!%cF&!#Ft6!}UC!#;\?4Q4!'Xv-1Q2OO1!+A''!t&C!#3dD!#3ED!~~L!#Ip$g!uz+!&u#,!#33~!#331f!&h}$Nf1!#DB-Q1@f1Q2Q!#3L-5O2S8n!&36&8n!$;@$!#3L&4O2!$2C+!#3L%5!#3L$6!#>/&!%p8a!#3ZBa!#3ZEP!#3_2=!vp$!#3_~!#3_R!#O6%dQ8e!vR&ef1O<i2h2Ho!sJ$hi2i1!&+1$ii2j3Hr!+--$j!s+$Ui2k2rg!s2$kQ7OQ7PQ7dQ!#IW-Xp!$ml5p+01Tf`Q6eQ!#I-jS!#555V!#555Y!#555\!#551Q1!&[{@!#Gjd!#v2%dO2O3S8o!#TnNo!}|$S8pQ!&5D1!}w@Q1!'w2&4oQ1NQ4o!tL$S8!$7W+8!$7W%!%pr$!|,%f0!+`l+1S8r!sy$!#GX~!#GX~!#GX=!yTo!&bTs;Q5aO7S8s!#D<O!yk'!&tSU4u!'sc'8t!#C3+5M!yJ&u!&af6!#5v%Q!~@,iO3S8v!t:$!#B+~!#B+~!#B+;!yGr!&hx~!&hx0!#@bC!&u}/!'sA$8w!z8I!#4B%!'s3jf0!'s'-8x!#4V&u!#=y5!zE+!#=O$f0Q1_!{1%!+n],S8y!z_24S8z!ta$!#=+~!#=+X6e!#=+-YO<Q7OQ7QQ7c!#<N7!%&r/p!#<N&g!#<N~!#<N~!#<Nhf!#<N${!#<NN{!#<N%|!#<NcfO2S8}!#<N+}!#<N4Q!#<A~!#<A~!#<A~!#<Am!#;zQ{!#;zV!#;i2!xe$~!'Hd7!#;T~!#;T~!#;T~!#;Tn!#:GK|!#:Ge!#:/+~!#:/DQ!#9^~!#9^`g!#9^-U!#9^%RQ7b!#9^7!%=0%!#9X'j!#9X~!#9X~!#9XhiO2O3S90!#9XM90!#9X$91!#9XciO2S9!$&m+92!#9X~!#9X~!#9X~!#9X~!#9XR!y?+!#9X_!xe$3!#9X~!#9X~!#9X~!#9X~!#9XO!~;&!#9Xi93!#9X~!#9X~Q1N!#8r$!#9X'Q!#9X%SQ7a!#9X7!%OF%!#9X'n!#9X~!#9X~!#9Xhm!#9X$4!#9XN4!#9X%5!#9XcmO2S9!+w_'Q96!#9X~!#9X~!#9X~!#9X~!#9XS4!#9Xf!xe$7!#9X~!#9X~!#9X~!#9X~!#9XP5!#9Xo7!#9X~!#9X~Q1N!#8r$!#9X'M!#9X%TQ7`!#9X7!%a\%!#9X'q!#9X~!#9X~!#9Xhp!#9X$!++CN98!#9X%9!#9XcpO2S9:!#9X+:!#9X~!#9X~!#9X~!#9X~!#9XS8!#9Xf!xe$;!#9X~!#9X~!#9X~!#9X~!#9XP9!#9Xo;!#9X~!#9X~Q1N!#8r$!#9X'I!#9X%UQ7_!#9X7!%sr%!#9X't!#9X~!#9X~!#9Xhs!#9X$<!#9XN<!#9X%=!#9XcsO2S9>!#9X+>!#9X~!#9X~!#9X~!#9X~!#9XS<!#9Xf!xe$?!#9X~!#9X~!#9X~!#9X~!#9XP=!#9Xo?!#9X~!#9X~Q1N!#8r$!#9X'E!#9X%VQ7^!#9X7!&-0%!#9X'w!#9X~!#9X~!#9Xhv!#9X$!%yGN9@!#9X%A!#9XcvO2S9B!#9X+B!#9X~!#9X~!#9X~!#9X~!#9XS@!#9Xf!xe$C!#9X~!#9X~!#9X~!#9X~!#9XPA!#9XoC!#9X~!#9X~Q1N!#8r$!#9X'A!#9X%WQ7]!#9X7!&@F%!#9X'z!#9X~!#9X~!#9Xhy!#9X$!&%6N9!&%6$S9E!#9XcyO2S9F!#9X+F!#9X~!#9X~!#9X~!#9X~!#9XSD!#9Xf!xe$G!#9X~!#9X~!#9X~!#9X~!#9XPE!#9XoG!#9X~!#9X~Q1N!#8r$!#9X'=!#9X%XQ7\!#9X7!&R\%!#9X'~!#9X~!#9X~!#9Xh}!#9X$H!#9XNH!#9X%I!#9Xc}O2S9J!#9X+J!#9X~!#9X~!#9X~!#9X~!#9XSH!#9Xf!xe$K!#9X~!#9X~!#9X~!#9X~!#9XPI!#9XoK!#9X~!#9X~Q!&s\$!#9X,9!#9X%YQ7[!#9X6!&dr&!#9X&70!#9X~!#9X~!#9Xg1!-E<$9!&1@N9!&1@$S9M!#9Xb1]O2S9N!#9X+N!#9X~!#9X~!#9X~!#9X~!#9XSL!#9Xe!xe%O!#9X~!#9X~!#9X~!#9X~!#9XPM!#9XoO!#9X~!#9X~Q1N!#8r$!#9X'5!#9X%ZQ7N!#9X7!&w0%!#9X'1!#9X~!#9X~!#9Xa!#8s$!&M'N9!&M'$S9Q!#9PcfO2S9R!#9P+R!#9P~!#9P~!#9P~!#9P~!#9PSP!#9Pf!xe$S!#9P~!#9P~!#9P~!#9P~!#9PPQ!#9PoS!#9P~!#9P~Q1N!#8j$!#9P'1O<!#9G7!'5j%!#9G'5!#Ky~!#Ky~!#KybZO3S9!&=#N9!&=#$S9U!#9GcAO2S9V!#9G+V!#9G~!#9G~!#9G~!#9G~!#9GST!#9Gf!xe$W!#9G~!#9G~!#9G~!#9G~!#9GPU!#9GoW!#9G~!#9G~Q1N!#8j$!#9G'0O<!/#Z$!s$5i2l3Fd!%|-$li2m2F!%^~$m!-`B$n21!%|<$1012!s/$0!%|Z%i2n3F1!%__$n!sSEo3F!w?&o!sSEp3F3!'8K$p!sSEq3F4!s3%q!sSEr3F4!uW%r!sSEs3F5!uW%s!sSEt3F7!u&%t!sSEu3F8!tU%u!sSEv3F9!tU%v!sS'0!sS<w4F10!w/%w!sTEx3Fsv!s3$x!tV=Q1!'uC3iQ1NQ2Lf1O2Q!'N<Dff!sU%Q6d!sV%!'uR6!sJ+f!sJ%!'uZ6!sJ+i!tF&l!sD8m!sD&o!sD8p!sD&r!sD8s!sD&u!sD8v!sD&x!sD8y!sD&|!sD8}!ur&!td81]!sD&!t$81!v2&!'v6,!sA+A!sA&!+&|5!s$'eQ!/IO%fO2S9XeQ9Xe!#E7'!-]L$NQ3EQ3<O2S9YQ3AQ3BfhO1fcf0Q9Y!#E=g!,ngg!#j+~!#j+,3<!#j+$!&LVN9!&LV$S9[!#E9b!wM%\!#E9+\!#E9~!#E9~!#E9S!,pC~!,pCC!#E,QZ!#E,e!xY%]!#?H6!%c;0!,=n~!,=n~!,=nA!,pE~!,pEE!#E0K[!#E0o]!#E0D!%a\$!%aK,fx!,Ht/!#EB~!#EBR9Y!#EB-6O<!#:A'3=!#9B+O5e!s>4Q6[!s?%!/#e&Q2MQ!/#T+Q1N!/[3%!&;j$df1f7!#@6$O!#BI$!-qK&!/YW$!/[^$S9^eQ9^!s{-!#?1&!t%0e!sy+6!sy=!s`+1dO3S9_eQ9_!t#/i!t#6m!t#+5!t#>!%}:'lO3S9`eQ9`!t#/{!t#6}!t#+4!t#>!/]24S9aeQ9aeQ2~!w/-1!t0524!t0$e!t0$!'f7%!t25g!/]`6S9b!/,n$\Q2~Q9b!{>%eOCi2y2D!yL%yi2z6Mmap_!+h_$zi2{!s6%!,&T${i2|!s6%!+nE$|i2}!s6%!,'%$}i2~!s6%!/:i$~i305MoutcpB2130i313Mfr!s3$1i323Mzs!s3$2i334Mout!s4$3i344Minp!s4$4i354Mwi!~'$35i366Mcode!s`%6i375Mwork!s5$7i385Mlen!sD%8i393Ms!tM%9i3:4Mrod!s4$:i3;3CSb!s3$;i3<5Csp47!s5$<i3=3CP!u{$3=i3>3CI!s3%>i3?3CI!v,$3?i3@3CS!s@%@i3A3CS!s@%Ai3B3CS!}H$3Bi3C3CZ!sM%Ci3D3CZO!s3$Di3E3CZ!sM%Ei3F3CZ!vx$3Fi3G3Cf!sZ%!~C%!u;$2_i3H3Cf!sL%Hi3I3Cf!wC$3Ii3J3Co!sY%Ji3K3Co!t\%Ki3L3Co!t5%Li3M3Co!sg%Mi3N3Co!sg%Ni3O7Cnofas!wN%Oi3P6Chook!vl%Pi3Q5CTOT0!s5$Qi3R6Cflush!s6$Ri3S3CWB!s3$Si3T3CP!sP%Ti3U3CI!s3%Ui3V2C!tN%Vi3W3CZ!tu%Wi3X3Cs!xd%Xi3Y4Cre!tX%Yi3Z2HgpB013Zi3[3Ha!s3%[i3\4Hput!s4$\i3]2HM!s2$]i3^2M'!s2$^i3_1!s=%_!{j$ei3`1c!s7$`!s7$`o").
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
