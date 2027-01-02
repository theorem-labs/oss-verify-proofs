(*         TRIAL            (ZI_INFLATE_P converter route): J6S/InflA_LenF carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateGarbBase InflateInvTab.   (* [comment removed for export] *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
     InflateGarbFast InflateInv InflateInvKit InflateInvRun InflateInvFastC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflArmLib6dp InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import L1SymSplitArm6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InffastModel InffastCtx InffastSafe IfSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import IfSpec6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import IfShape.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflA_Len3p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflatePHead.   (* P2-A: inflate_fast at iset_head *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require InflFfHead.   (* image-free, over J6S's InffastSafe *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_InflA_LenFp () := KReplay.lz_vm "#%H$I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t/t5icall!t#xregs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C!vuV4D17b3J6P;InflA_Len3p9len_factsC!wpf:!wp&Inv4RINV!tu`9InflCtx6p5cv_NI!ssoOI!ssi4LMEM00K!{Ls2iw01!ugj4LFIX!v[kLVARSC56Stdlib6ZArith6BinInt1Z2le!|z>Z02C!vGs7ir_have!t#xleft!ub>t!tCxbits!~_25Logic3and!~z4!sA%2eq!s@/!w@60!tzvs_san!x_A1!tEt8is_w!x`x!t$$siz!t$znex!yGh6ZIface7arr_len!t{t9is_window!#6omWN!zv9or!zXi!v3/get!#:jrCINV!}/:x!#=E=4bool!uWi!t\-6tab_ok!#9js8codetype!#7Mh!u$-3cat!|cxcodes!t$t:is_lencode!t&{bitsK!yMA1!{'sc!#4/Y!~11Dec6p7cofs!zB~pe03!wAt;is_dist!xFx!t''bitsI8!t'U6CatSim6msteps!#IW]2DP5DPImg5psegsC!tZV8PropExec4mkstC!#Kv?7Z_to_bv!yo]D6P6Segs6p7s6p_romC;!zc^!#LK+Fp3FXG8lf_tower!v$agetrK!#NxC1K!#8s64True01C9!tOU2E1:SymEx2Expr2z!#=&nZP!{lt6ir_ou!#GZ<3sub!u8nsp!vrZ9!vr%Tac6reg_in!#72<list!#U0-!sF81!#7rA2!ukj6ic_ret!{1W5Hoare6ret_ok!wJnR0!#3#@4BvWf!t>kic_sp!yt=add!t8j9IMG6P_TOP!swlNF_FRAME!swj;INF_SCRATCH!v0=pow!sC<6modulo!wbnZ!vLk4ic_S!srkcv!srl5ic_I0!|Ln!ssmic_P!thoP!thoWB!thn!ssl8ic_flush!svkcv!svp7ic_TOT!wOk7cv!suo8ic_hooks!xInfa!sso!#9mj6cv_opq!stj9ic_nofastI!#D[<!wkk6ic_o_Z!stkoffimg!tjpS!stpI!stpP!stpW!~und_fZ!#FzY6SymAux3sep!t_qS!suqI!suqP!suq!x;qZ!vZqZ!vZqZO!suq!vZqS!ucqS!y?qS!ucqI!tlqI!tlqP!suosp47!suj9ic_Sbel!#o9k6lm_ro!#P{eRod6p;rod6p_clear!toj5lm_sc!#_/[2DP2Zi4IS6P;is6_scalarsK!#9hU3J6S8ISLayout7is_ptrs!#xfu9iset_head!t%t3w_!#Fcnh!#WKj7lm_lens!#>GZMemRel5cell!#nK<3na!#^>>!sE$!x<u7!#p5$s!vHnwork!tvx!t#[!tv68lm!#u&\!#4V9winC!$+}7not!#3tmi!$#pt8ic_input!~0wc!w%no!tqv6ir_!uqzr!#6{uc_outbuf!yhnz!#6skizs6p!thnf!#==j8iframe!tkl7!zK%c!#8``4cell!#5$mmap_f!taa6mapped!tcrZ!svrS!svrP!svrW!$<Z?3!t<eRod6p8A6P_JTAB!#3ms7ir_hold!t#x!$<Nj!t#05ir_in!#q9;=pow_lt_mono_rI4!sM&9micromega:ZM!s1';!sb%!td$!$9&>list00K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!$,272eq!t<8!sr-=!sr0C!xi<4find!uvI3!{8<>pow_pos_nonneg!sN<:pow!sJ&K!{]M2!tmD5Psatz06!sOK2!tLN1!|c@3!sD@2!|cF8!z^E!#NG<!$Zy&2!skE7!tZF5!y>+5Lists4List2In!}d=prod00K!sFA!$W:j;saved_slots!$,V@;bv_unsigned!#Lv76eq_ind!zh<7add_0_!#Cy`<InflArmLib6p<pins_of_reg!#T#,!w/%7ListDef6Forall02I!#lU\Ex28sidecond00C!sobc_denot!$61c3mkEC!#VN;ap!$7;eNoVals!snd2F0!udeF0'K!x1j1K!$i'?5Instr;branch_!sX$5K!$>sc4e!#4#$!soj1!v'k3!soa6region!t^m5!$B~eed!#=559SatDivModCZ_mod!#;}%!s,&!#77;:comparison00!#54<!sL%e!#9+D3!sIE4!#9OE6!sJF3!#7O78!#7O$_r!#PY`<cell_read_at!#@}H1!$;g<mul!$;g<of_na!$FL<9mod_small!xd6;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!wU9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#h|?0!$O0_3rdn!#BcC1!$yT:?!s<26BvBase=bytes_le_to_Z!#>QB1!#=``9scs!#=ai=!t`%!#@Z$v!#Kg73and!#6c[!#9433!u%d7!#B[$kI!t`j0!#8Eevv!uMd8vb_go!#A'f8f!spk7rg!sp$I!#=?g!#F>a7flat_ok!#EP<snd!t1a6sok!t0@fst!~wK>Riscv!sE+8store_ok!#9c<to_na!~1e>symex_!t>'!$?J2Peano2le!#?944Znat5Nat2Z6inj_le!#7RA7!#:t%!zpe!y~&!zpe;!us&ound!#OVl3ilS!tid4RVal!#F&`9sym!%6o%1!}Jbsentry00K!smh!t\b!uN-!#3'a3run!y[e!uK$!t_%!~j<6length!#5&aregs_ok!#4eb_reg!#8=echanged!soesr_pi!$-V\!so%5sr_i!#7xbinv!v~d4s_pc!sia9mem!#C9_!v2+_log!#F~V7CatExec6wbytes!#F^RZ_to_le_!sc$!%3/=N0!$g5A5bv_eq!#j%9x01!#PH;tra!yhc6s!%+K$!{Fc:!$mJ$_sub".
Local Open Scope Z_scope.
(* [comment removed for export] *)
#[local] Transparent bkv sbv.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*     (         , step 2 of         's method): open disjunctions hidden from lia over each walk, shown again after it *)
Definition lia_hid_inflalenfp (P : Prop) : Prop := P.
Ltac hide_disj_inflalenfp := repeat match goal with H : ?A \/ ?B |- _ => change (lia_hid_inflalenfp (A \/ B)) in H end.
Ltac unhide_disj_inflalenfp := unfold lia_hid_inflalenfp in *.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma arm_LEN_dec1' : forall s c r,
  ir_have r < 6 \/ ir_left r < 258 \/ 8 <= ir_bits r ->
  arm_LEN ivar_16 (mkW s c r)
  = match DECODE1 (is_lencode s) (is_lenbits s) (mkW (iset_back s 0) c r) with
    | ARun last w1 => len_after1 (iset_back s 0) last w1 | ALeave w1 => ALeave w1 | ARet rc w1 => ARet rc w1 end.
Proof.
  intros s c r Hl. unfold arm_LEN. mstep1 (@gr_eq iregs).
  replace (iv_fast ivar_16 && (6 <=? ir_have r) && (258 <=? ir_left r) && (ir_bits r <? 8)) with false.
  2:{ symmetry. destruct Hl as [Hl|[Hl|Hl]]; [replace (6 <=? ir_have r) with false by (symmetry; apply Z.leb_gt; exact Hl)
                                        | replace (258 <=? ir_left r) with false by (symmetry; apply Z.leb_gt; exact Hl)
                                        | replace (ir_bits r <? 8) with false by (symmetry; apply Z.ltb_ge; exact Hl)];
      rewrite ?Bool.andb_false_r; reflexivity. }
  cbv iota. rewrite abind_run, set_back_eq. cbn [iv_aux ivar_16 sbv]. mstep1 (@gs_eq inflate_state). rewrite abind_run.
  destruct s; reflexivity.
Qed.

(* [comment removed for export] *)
Lemma arm_LEN_fast : forall s c r,
  6 <= ir_have r -> 258 <= ir_left r -> ir_bits r < 8 ->
  arm_LEN ivar_16 (mkW s c r)
  = let w1 := LOAD (inflate_fast (RESTORE (mkW s c r))) in
    if is_mode (w_s w1) =? TYPE then ARun tt (mkW (iset_back (w_s w1) (-1)) (w_c w1) (w_r w1)) else ARun tt w1.
Proof.
  intros s c r Hh Hl Hb. unfold arm_LEN. mstep1 (@gr_eq iregs).
  replace (iv_fast ivar_16 && (6 <=? ir_have r) && (258 <=? ir_left r) && (ir_bits r <? 8)) with true
    by (symmetry; rewrite (proj2 (Z.leb_le _ _) Hh), (proj2 (Z.leb_le _ _) Hl), (proj2 (Z.ltb_lt _ _) Hb); reflexivity).
  cbv iota. unfold amodify. rewrite abind_run.
  destruct (LOAD (inflate_fast (RESTORE (mkW s c r)))) as [s1 c1 r1]. cbn [w_s w_c w_r].
  mstep1 (@gs_eq inflate_state).
  destruct (is_mode s1 =? TYPE); [rewrite set_back_eq; cbn [iv_aux ivar_16 sbv]; reflexivity | reflexivity].
Qed.

(* [comment removed for export] *)
Definition lf_tower (v : icv) (s : inflate_state) (r : iregs) (M : word -> option byte) : word -> option byte :=
  wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M
    (zw (cv_ZP v)) (Z_to_le_bytes 8 (cv_I0 v + ir_next r)))
    (zw (cv_ZP v + 8)) (Z_to_le_bytes 4 (ir_have r)))
    (zw (cv_ZP v + 24)) (Z_to_le_bytes 8 (cv_P0 v + ir_put r)))
    (zw (cv_ZP v + 32)) (Z_to_le_bytes 4 (ir_left r)))
    (zw (cv_S v + 96)) (Z_to_le_bytes 8 (ir_hold r)))
    (zw (cv_S v + 104)) (Z_to_le_bytes 4 (ir_bits r)).


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition mbyte (M : word -> option byte) (a : Z) : Z :=
  match M (zw a) with Some b => bv_unsigned b | None => 0 end.
Definition mem_ob (M : word -> option byte) (P0 NO : Z) : arr := arr_init NO (fun i => mbyte M (P0 + i)).

Lemma mem_ob_len : forall M P0 NO, arr_len (mem_ob M P0 NO) = NO.
Proof. intros. reflexivity. Qed.
Lemma mem_ob_get : forall M P0 NO i, arr_get (mem_ob M P0 NO) i = mbyte M (P0 + i).
Proof. intros. unfold mem_ob, arr_init, arr_get. cbn. destruct ((0 <=? i) && (i <? NO)); [| reflexivity]. rewrite FMapPositive.PositiveMap.gempty. reflexivity. Qed.
Lemma mbyte_range : forall M a, 0 <= mbyte M a < 256.
Proof. intros. unfold mbyte. destruct (M (zw a)) as [b|]; [| lia]. pose proof (u8_range b). lia. Qed.

Lemma mem_ob_cells : forall M P0 NO, mapped M P0 NO -> 0 <= P0 -> P0 + NO <= 2 ^ 64 ->
  cells DPImg.psegs M P0 1 1 NO (arr_get (mem_ob M P0 NO)).
Proof.
  intros M P0 NO Hmap HP0 HPN i Hi. rewrite mem_ob_get. unfold cell, mbyte. cbn [rdn Z_to_le_bytes].
  replace (P0 + 1 * i) with (P0 + i) by lia.
  pose proof (Hmap (zw (P0 + i)) ltac:(rewrite u_zw_small by lia; lia)) as Hx.
  destruct (M (zw (P0 + i))) as [b|] eqn:E; [| exfalso; exact (Hx eq_refl)].
  cbn. f_equal. f_equal. symmetry. apply Z_to_bv_bv_unsigned.
Qed.

Lemma mem_ob_prefix : forall M P0 NO put f, cells DPImg.psegs M P0 1 1 put f -> (forall i, 0 <= i < put -> 0 <= f i < 256) ->
  mapped M P0 NO -> put <= NO -> 0 <= P0 -> P0 + NO <= 2 ^ 64 ->
  forall i, 0 <= i < put -> arr_get (mem_ob M P0 NO) i = f i.
Proof.
  intros M P0 NO put f Hc Hf Hmap Hput HP0 HPN i Hi. rewrite mem_ob_get. unfold mbyte.
  pose proof (Hc i Hi) as X. unfold cell in X. cbn [rdn Z_to_le_bytes] in X. replace (P0 + 1 * i) with (P0 + i) in X by lia.
  pose proof (Hmap (zw (P0 + i)) ltac:(rewrite u_zw_small by lia; lia)) as Hx.
  destruct (M (zw (P0 + i))) as [b|]; [| exfalso; exact (Hx eq_refl)]. cbn in X.
  injection X as ->. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. pose proof (Hf i Hi). rewrite Z.mod_small; [reflexivity | lia].
Qed.


(* [comment removed for export] *)
Lemma cell1_same : forall (M M' : word -> option byte) a v,
  cell DPImg.psegs M a 1 v -> cell DPImg.psegs M' a 1 v -> M (zw a) <> None -> M' (zw a) <> None -> M' (zw a) = M (zw a).
Proof.
  intros M M' a v H1 H2 Hs Hs'. unfold cell in *. cbn [rdn Z_to_le_bytes] in H1, H2.
  destruct (M (zw a)) as [b|]; [| exfalso; exact (Hs eq_refl)].
  destruct (M' (zw a)) as [b'|]; [| exfalso; exact (Hs' eq_refl)].
  cbn in H1, H2. injection H1 as H1. injection H2 as H2. rewrite <- H2 in H1. congruence.
Qed.

(* [comment removed for export] *)
Lemma icset_cursors_facts : forall c nx hv pt lf,
  let c' := icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c pt) lf) nx) hv in
  ic_next_in c' = nx /\ ic_avail_in c' = hv /\ ic_next_out c' = pt /\ ic_avail_out c' = lf
  /\ ic_input c' = ic_input c /\ ic_outbuf c' = ic_outbuf c /\ ic_msg c' = ic_msg c
  /\ ic_total_in c' = ic_total_in c /\ ic_total_out c' = ic_total_out c /\ ic_adler c' = ic_adler c /\ ic_data_type c' = ic_data_type c.
Proof. intros. destruct c. repeat split; reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition ffok_stmt : Prop := forall (NI NO WN TOT0 : Z) s c r ob,
  pinvc NI NO WN TOT0 (mkW s c r) -> is_mode s = LEN -> 6 <= ir_have r -> 258 <= ir_left r ->
  arr_len ob = NO -> (forall i, 0 <= i < ir_put r -> arr_get ob i = arr_get (ic_outbuf c) i) ->
  (forall i, 0 <= i < NO -> 0 <= arr_get ob i < 256) ->
  ff_ok (iset_bits (iset_hold s (ir_hold r)) (ir_bits r))
        (icset_outbuf (icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r)) (ir_left r)) (ir_next r)) (ir_have r)) ob) r = true.
(* [comment removed for export] *)
Definition fastok_stmt : Prop := forall (NI NO WN TOT0 : Z) s c r,
  pinvc NI NO WN TOT0 (mkW s c r) -> is_mode s = LEN -> 6 <= ir_have r -> 258 <= ir_left r -> ir_bits r < 8 ->
  gFAST (mkW s c r) = true /\ pinvc NI NO WN TOT0 (LOAD (inflate_fast (RESTORE (mkW s c r))))
  /\ ir_bits (w_r (LOAD (inflate_fast (RESTORE (mkW s c r))))) < 8.
(* [comment removed for export] *)
Definition gfast_ob_stmt : Prop := forall s c ob r, arr_len ob = arr_len (ic_outbuf c) ->
  (forall i, 0 <= i < ic_next_out c -> arr_get ob i = arr_get (ic_outbuf c) i) ->
  ffG (mkW s (icset_outbuf c ob) r) = ffG (mkW s c r).
(* [comment removed for export] *)
Definition fframe_stmt : Prop := forall s c r,
  let w1 := inflate_fast (mkW s c r) in
  ic_next_out c <= ic_next_out (w_c w1)
  /\ arr_len (ic_outbuf (w_c w1)) = arr_len (ic_outbuf c)
  /\ (forall i, (i < ic_next_out c \/ ic_next_out (w_c w1) <= i) -> arr_get (ic_outbuf (w_c w1)) i = arr_get (ic_outbuf c) i).

(* [comment removed for export] *)
Lemma pinv_LEN__LEN : forall NI NO WN TOT0 s c r,
  pinvc NI NO WN TOT0 (mkW s c r) -> is_mode s = LEN_ -> pinvc NI NO WN TOT0 (mkW (iset_mode s LEN) c r).
Proof.
  (* E9p (      ): pinvc = pinv0 (InflateInv) + bcnt; the mode change leaves the registers, so bcnt carries over *)
  intros NI NO WN TOT0 s c r PI Hm. apply pinvc_pinv0 in PI. destruct PI as [PI PBc].
  apply pinvc_pinv0. split; [| exact PBc]. clear PBc.
  pose (w := mkW s c r). change (mkW s c r) with w in PI. change s with (w_s w) in Hm |- *. change c with (w_c w). change r with (w_r w).
  clearbody w. clear s c r.
  dworld w. cbn [w_s is_mode] in Hm. pinv0_open PI. subst f_mode. sinv_triage. wred. pinv0_auto.
Qed.

Section LenFast.
  Variable v : icv.
  Hypothesis C : ictx v.

  (* [comment removed for export] *)
  Hypothesis IFAST : inflate_fast_spec6p.
  Hypothesis FFOK : ffok_stmt.
  Hypothesis FASTOK : fastok_stmt.
  Hypothesis GFAST_OB : gfast_ob_stmt.
  Hypothesis FFRAME : fframe_stmt.

  Ltac open_lfacts HD :=
    destruct HD as (Hsane & Hwh & Hwn & Hwl & Hws & Hwb & CI & (extL & TL & HextL) & Hlofs & (extD & TD & HextD) & Hdofs).

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma lf_pre : forall s c r R M,
    len_facts v s c -> RINV (cv_NI v) (cv_NO v) r ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R ->
    6 <= ir_have r -> 258 <= ir_left r -> ir_bits r < 8 ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1458))) M s6p_rom) (mkst R1 (Z_to_bv 64 AddrP.f_inflate_fast) (lf_tower v s r M) s6p_rom)
      /\ getr R1 10 = zw (cv_ZP v) /\ getr R1 11 = zw (ir_out r) /\ getr R1 1 = zw (addr! (AddrP.f_inflate + 0x1494)) /\ getr R1 2 = zw (cv_sp v - 224)
      /\ (forall k : reg, reg_in k [1; 10; 11; 12]%bv = false -> getr R1 k = getr R k).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflA_LenFp ()) [] "#8Wcp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3p'4g0000g001Qg002jg004Cg004oS10g005MS11g0062S12g006WS13O1O1S14O1S15g007<S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g007_S1?Q!sv&8!sd%@O1pB1!tv%8Ap,1vf4f3O3g009TS1Ag00:hS1Bp,1vO1g00<5S1C!s4%!sN&=!sC$g00>PS1Df6f5f4O3f2!sC$?fS1E!s}%O2g00A2S1Fp,1vQ1Df8f7f6O3f5!sQ$B?S1Gg00B[S1H!uX$1!u[+IO1S1Jg00C9S1Kf7O1O2Q1GQ!sO,;O1!sQ%Lg00DRS1Mf8O1!tB$EkS1Ng00FGS1Of9O1!s]$!vQ$P!sG$G`S!wj$H;S1Rg00HUS1Sg00I3S1Tf<!sW&3O1O3Q1Q!s%$Gg00JLS1Ug00JjS1Vf<!tb+!s2$g00LDS1W!s>%O2!s_+Q!sZ$M^S1X!sZ-!s2$Q!sU2RQ!tU$O8S1Y!s1%PKS1Z!sJ%g00QfS1[!wR%!th$g00S3S1\!s`%!st&Q1UO3!s82!s[+!t7&S!ti+f0O2S1]Q1Nf0!sN,2O2S1^!u6/SMS1_!s_$Zf>O1f1O3S1`O2Q1NQ1`!w^'2!w^&S1aO1S1bO2O2!z,%i201ipB1120!u/%T`S1cQ!z#'Q!yz+;!uP'V4S1d!t@$!t|%Rg00VNS1eg00VnS1fg00XDS1gg00Y`S1hg00[3S1if=!wT$\MS1jf=!vY&]iS1kf=O1f0O4g00_ES1lO3Q1Gf0g00_eS1mQ!sV&!uv$i213extpB012!w{$Qg00a9S1nQ1j!wX$1!te$!tq0Q1eQ!tg$bHS1oQ1hQ!t]+cdS1p!t]+eAS1q!t]'Q!tX+Q1mQ!sL&!tS$!tL,nQ1p!tD%O2!s$3!tS$>!s%$Qg00f^S1rg00gbS1sg00hjS1tp,2fxf;g00ilS1uQ1<!wz-!|`%!s%%!s8/!s>/!|M$vO1S1w!}0%!xV%x!s3,!s9'yO2S1zf:g00jRS1{O5Q!tN'0Q!tI?!tO/1!sD17O1S1|O1S1}!t?3!tK1~O2S20g00k^S21p,1vf>f<f:O4Q1{O5!~/&R!#5w$m4S22!xn$n6S23Q15!th'4O1S2!s'$5g00nYS26O3S27!x'$o5S28g010:S29!|@&1S2:O3S2;!t-+Q22f0Q!s|,1!s|&<O1S2=Q!sw%>O2S2?Q!su$1GS2@!xR&3!sm<3O1!sb&AO2Q28!vj-!wx2!wa52BO1S2CO3S2D!t/<!#9`'2E!t7&F!t7$g012_S2Gg013<S2H!}o'!x9/!wy/!sk&IO1S2J!s2%KO1S2LO1S2MO1S2NO2S2OO1S2PO3S2QQ16Q15O1S2R!|Z%g014IS2Sf0g015QS2TQ2RQ2AQ!s/&7!s/'>!s/'!u</!tH$UO1S2V!u?$g0161S2WQ2RO1O3O3S2X!s,%YO2g016QS2ZO3S2[!v7,2f1O2S2\Q22f=f1O2O3!#4~&21kpB112!}?-i232R1!}k$3O2f7!#7+&Tf>!#9J7Q1UQ1Vf?!#9@,?!#8d$?!#9;4Q1X!sP-X!sP7!t<%Y!#7M%!sS&!#9#-Q!#8z-?!#8z3?!#8z9!#8X+Q!#8S'A!#8S%2]!#8S$2]Q!#8>-!#89'Q!#847>!t]&!#6<5Q1g!#67%@O1Q1jf@!u>%kf@!#6,7!sG%!#6,1QQ!#7N$?O!#7N=Q!#7I'!t8$p!t8'q!t8:p!t87nQ1p!t5%O!#7?5!xW1@!xW-!tA$W!s9%!xW5!sP,X!sP7!xW1@!xWB@!xW4@!xWNB!xW'^!xW&^!xWO?!xWGA!xW%A!xW'A!xW:A!xW=@!xWI!t8$p!t8'q!t8:p!t87n!xo0!xU1!#<n+Q1rQ1s!#;7'?Q1zf>Q!#;K120Q!#::%Bf@f>!#::/!#98/?Q28Q2@!tE&!sF%D!s+$QQ2RQ!#4X+\Q22fA!#4O-!#4J2!#4D'0!xR-VfB!zQ-B!z#%B!zQ9C!zQ-C!sP%C!zQ<C!zQBC!zQ4C!zQNE!zQ'_!zQ&_!zQOB!zQGD!zQ%D!zQ'D!zQ:D!zQ=C!zQI!t8$p!t8'q!t8:p!t87!zQ$C!zQ9!x'1D!x'-!t?$W!s9%!x'8D!x'BD!x'4D!x'NF!x''!#J\%2`!x'OC!x'GE!x'%E!x''E!x':E!x'=D!x'I!t8$p!t8'q!t8:p!t87n!xC0O!#3TFCQ1zfB!#3T<FfDfB!#3TDD!#3TGE!#3TSXfF!y}-F!y}%F!y}<G!y}BG!y}4G!y}NI!y}'a!y}&a!y}OF!y}GH!y}%H!y}'H!y}:H!y}=G!y}I!t8$p!t8'q!t8:p!t87!y}$G!y}7!wW4H!wWBH!wW4H!wWNJ!wW'b!wW&b!wWOG!wWGI!wW%I!wW'I!wW:I!wW=H!wWI!t8$p!t8'q!t8:p!t87n!wo0O!~TEGQ1zfF!~T=JfHfF!~TEH!~THI!~TK!yQ1J!yQBK!yQ4K!yQNM!yQ'c!yQ&c!yQOJ!yQGL!yQ%L!yQ'L!yQ:L!yQ=K!yQI!t8$p!t8'q!t8:p!t87!yQ$K!yQ5!w21L!w24L!w2NN!w2'd!w2&d!w2OK!w2GM!w2%M!w2'M!w2:M!w2=L!w2I!t8$p!t8'q!t8:p!t87n!wJ0O!}[CKQ1zfJ!}[=NfLfJ!}[EL!}[HM!}[K!y+-N!y+4N!y+NQ!y+'e!y+&e!y+ON!y+GP!y+%P!y+'P!y+:P!y+=O!y+I!t8$p!t8'q!t8:p!t87!y+$O!y+3!vV=R!vV'f!vV&f!vVOO!vVGQ!vV%Q!vV'Q!vV:Q!vV=P!vVI!t8$p!t8'q!t8:p!t87n!vn0O!|ZAOQ1zfN!|Z=RfPfN!|ZEP!|ZHQ!|ZK!xP:T!xP'g!xP&g!xPOR!xPGT!xP%T!xP'T!xP:T!xP=S!xPI!t8$p!t8'q!t8:p!t87!xP$S!xP1!uk:S!ukGU!uk%U!uk'U!uk:U!uk=T!ukI!t8$p!t8'q!t8:p!t87n!v'0!{;@SQ1zfR!{;=VfTfR!{;ET!{;HU!{;K!we7U!weGX!we%X!we'X!we:X!we=W!weI!t8$p!t8'q!t8:p!t87!we$W!we/!uMCY!uM%Y!uM'Y!uM:Y!uM=X!uMI!t8$p!t8'q!t8:p!t87n!ue0!z2>WQ1zfV!z2=ZfXfV!z2EX!z2HY!z2K!wG@[!wG%[!wG'[!wG:[!v55!s~@\!s~%\!s~'\!s~:\!s~1!xE,\!xEI]!xE%]!xE']!xE:]!xE:\!xEF[Q1zfZ!xE=^f\fZ!xEE\!xEH]!xEG!sD%!#;l%!wE7^!wE%^!wE'^!wE:^!uu,!sm7_!sm%_!sm'_O1f1!sm-1!sm&_!sm%!x+,`!x+Ia!x+%a!x+'a!x+:a!x+:`!x+F_Q1zf^!x+=bf`f^!x+E`!x+Ha!x+Q!w74!v/$j!v/'k!v/$3!v/-4!w7&b!w73c!w7Id!w7%d!w7'd!w7:d!w7:c!yF0!tH$d!tHIe!tH%e!tH'e!tH:e!tH:!t`&!xW>cQ1zfb!xW=ffdfb!xWEd!xWHe!#6|J!vB$f!vBIh!vB%h!vB'h!vB:h!vB:g!y+-!t7@i!t7%i!t7'i!t7:i!t7:!tO$!wQ>gQ1zff!wQ=jfhff!wQEh!wQHi!#;O_!v1'k!v1%k!v1'k!v1:k!v15!s~@l!s~%l!s~'l!s~:l!s~1!w/&l!w/BkQ1zfj!w/=nflfj!w/El!w/Hm!#:9_!v/'n!v/%n!v/'n!v/:n!#3q/!sm4o!sm%o!sm'o!#:97!sG%!zw,p!vnBoQ1zfn!vn=rfpfn!vnEp!vnHq!#8{Y!uy'q!uy%q!uy'q!#8{7pfr!uy0sO1O1g017!uH$p,1CO2g018?Q22g019@S2h!#Ki%!$:d2g01:MS2i!s<-O2dO3S2jO2!s{$;0!s{,!v6$Gg01<=S2kQ2kg01<Zg01=kS2l!tC$?<S2mO2Q!$:<&!s[&N!s7+g01@OS2nQ2E!$='&!s%$!$:E$oO1S2pO1S2qO1S2rO2S2sO2!vI$Sg01@lS2tQ!$;A/9O1S2uO2S2vQ1UO3S2wO2S2x!t]$AL!u42NQ1UQ!$>r'2S2y!tn'k!s=+Q1HQ!$;k$zO2Q!tN,Q2t!sJ-PO2S2{!tA&|O2S2}O2S2~g01BY!tD6g01CeS30!tI+31!tI,!s='!$Bv32Q2!#e1$!s$&S32O2S33!te2!sf+!v$$34!te%35O2S36O2S37g01E1!te9F>S38!te,9!te-!s=&!#RB'!v-&S3:!xz%!t~$7O1S3;!sJ-S3<!t'$!#Rw&!x\+!xI$3=O2S3>O!u?$?O2S3@O2S3Ag01GK!tp9HXS3!t+-C!tp-!#T'2!tp+D!tp'U!sB-S3E!s{$!s7&Q!tU'FO2S3GO2S3Hg01Ie!tU2G!tU%K2S3I!sq,J!tU-!s=&!#g5+!yO'\Q!#3S%S!sB+!wc&K!s=&!sb,U!#gk'!zh'!su-1G!sg,!|M/2<O1S3LO1S3MO2S3N!#6`'!sh$!u#,!yD-!t@'!yD%O!tH&!s$'S3Pg01L?!u{9MOS3Q!u{,RQ1GQ!s7'Q1JO2S3SO2S3Tg01N_!sj9OnS3U!tf,NQ!s4'!uP-;O1S3VO2S3W!tc%Xg01Q=!sw2!sz,RMS3Y!sz0!s4&Q!sg%!sU2SZS3Z!sU0Z!sU5!sR&TgS3[!sR0[!sR0O2O2g01V5p!#6~-WFS3\g01Wb!s=0Y0S3]!#3N+2z!s<$Z>!uO-3]!~/,3!t&%[!#4w/!y2%!{x-^!sZ$!}d5!#9b$g01\Z!sf5!{|-_!sf$!|Z5!sf+]h!tn2!{W5g01_6!ua0`ES3`Q2G!s%$!#7Z&2lO2S3aQ2mO2S3bQ2kQ2l!s4&c!v604g01aG!tF/`Q3bQ3c!v<04g01bV!sL/^!sO-!v144!uI+c!~D/3_!s[-!u~4!s[,e4!t^8!v+44g01fC!sR1!uR-!u84gR!sR>!u;5g01ha!sX>!u85g01j0!sX>!u88k!~b/!vv&!u/,!v|@lNp!v|4!sa/!w&>m]!tv1!s^0!tv8nl!sX2!tg3!v0920;p!uV4!sa5!tA5!ty'21Jp!u\4!t83!sg@2!#>i/!|5/!#81,3L!#>9$dO2S3eO2g023h!s^133Q3b!s@$5!xD$Q1Dp+01Vp+01Up+01TO3p+01Rp+01O!us$6G!s7$O1g027Z!s[-W!s`,O3S3fp+01Sp+01P!s^$8g!s7$!w]+g02:7!yc,!#9g+g02;Bg02<]S3gQ3f!sQ$>2!sE'!ss$??!tG-X!tL,O3S3h!u-$p+01Q!sR$@NS3iQ1s!s=$!#Al>24O1S3j!#Aj+kO2S3lQ2Eg02ARS3mQ3mg02B1S3n!sH%o!$Y=5!sm%pO1S3qO1S3rO1S3s!#K6$_Q1Sg02BPQ3gQ3!#Tm&7g02Ci!uH-Y!uM,O3S3tp!wU'RO4Q!uC+U!#D1A11Q2UO1S3u!#D9-O2S3vQ2EQ!u381|O1S3wO1S3xO1S3y!s[%!u0+E8!u0$t!u0-FQ!u0-Z!u5,O3S3zp!y&'S!u0/V!u0E!wN,!u,,{Q3;Q!wL$Q3oO1S3!t{$}!sg-!$be0!#@r$~!so1!#y8&i!u?$z!u?-Ga!u?-[!uD,!{i%!yw$T!yh$HoQ3KO1S40!uI,X!}f-!#M>%3mQ3n!}v-!#zZ'Q3g!t4&\!t9,O3S4!u`&O7!~G+I!~7$Q41p!y$'U!vg/X!#4#,!tD3B!tD/g02JUg02KoS42Q!t7,g02MD!um-]!td,O3S4!up$!x=$V!tE/Y!#4],!tE1g02NRS44g02OjS45Q43O!yV/Q?Q42!s;&!tN&R!#3K-^!tS,O3S46p!wL'W!w@$Sgp,1v!s;$!sn$6O1O3g02U4!sj-_!so,!x%%!w#$X!sg$VAS47!sj'[O2g02W!z~/`!sg,O3S48p!v,'Y!se$X`S49!u{&\!{'$aQ1HQ!~B$4:O2!z\'!s%%}O1S4;O1S4<O1S4=O1S4>Q2@Q45Q48!uy$5g02Yc!tO-a!tT,!u3%!v'$Z!tL$[3S4?!s:$!#?#$!uq$\8!sd-b!si,!sd%!u}$[O4Q!s_%^!#A`/3g02]H!se-c!sj,!se%!v$$\!se+_!#?g/3g02^X!se-d!sj,!se%!u>$]!se+!#;+5!sk$_h!sk-e!sp,!sk%!uE$^O4Q40!sn&b!#;b5!#Y4&!u[$!$zh$!sj%!#[}'=Q22!t&$Q!$j7$P!#Z6$!sA2!#X8$P!$j`$4@!$kq$!#T,'1S4A!s]87O2Q2:!sA8>!sj&Q!sj,B!tI>HQ3~O1S4C!tQ&D!se&lO1S4E!s_=3!$nY%4!$ld&2a8!#6S2!#5v'2qO1S4G!#5p0O1S4HO1S4I!tm@11Q2JO1S4!s'$K!tD&L!$o;-2oO1S4MO1S4NO1S4O!ufAuO1S4!w9'Q!u5+VS4R!#^|&!sa;pO1S4S!sa&T!tR,!$ug6!uf7UO1S4V!ufC!$oz$!t4&WO2Q22Q!#^['4WO2S4XO3!w]9;!s]&Y!s]3YO2S4Z!#SH-!s$'!#bv<p+01fQ1zp+01e!#b|;p+01ip+01g!sN$!#c,C!sQ$!v0$!#c0Ap+01h!$K/M!v''f!}%=gQ!|s$!|e7g!|e=g!|e%!|W7gQ!|A$!|97gQ!|'$!{F7gQ!{$$!zh7gQ!zR&Q!zM9gQ!z7$!y\7g!y3$Q!y34g!xl$Q!xl;!sk1h!v@=h!v@=h!v@=h!v@=h!v@=h!v@=h!v@Bh!v@=h!v@:h!v@=!|+Aj!|+&i!|+@mp+01k!sN$!|+Hk!|+Kl!|+Vj!xO=k!xO=k!xO=k!xO=k!xO=k!xO=k!xOBk!xO=k!xO:k!xO?!si1l!u{=l!u{=l!u{=l!u{=l!u{=l!u{Bl!u{=l!u{:l!u{;!{JAn!{J&m!{J?21p+01o!sN$!{JHo!{JJ20!{JVn!x2=o!x2=o!x2=o!x2=o!x2=o!x2Bo!x2=o!x2:o!x2=!sg020!u^<20!u^<20!u^<20!u^<20!u^A20!u^<20!u^920!u^9!zh@22!zh%21!zh@5p+023!sN$!zhG23!zhK4!zhU22!wm=3!wm=3!wm=3!wm=3!wmB3!wm=3!wm:3!wm;!se14!uA=4!uA=4!uA=4!uAB4!uA=4!uA:4!uA7!z-A6!z-&5!z-@9p+027!sN$!z-H7!z-K8!z-V6!wP=7!wP=7!wP=7!wPB7!wP=7!wP:7!wP9!sc18!t|=8!t|=8!t|B8!t|=8!t|:8!t|5!yLA:!yL&9!yL@=p+02;!sN$!yLH;!yLK<!yLV:!w3=;!w3=;!w3B;!w3=;!w3:;!w37!sa1<!t_=<!t_B<!t_=<!t_:<!t_3!xjA>!xj&=!xj@Ap+02?!sN$!xjH?!xjK@!xjV>!vn=?!vnB?!vn=?!vn:?!vn5!s_1@!tBB@!tB=@!tB:@!tB1!x0AB!x0&A!x0@Ep+02C!sN$!x0HC!x0KD!x0VB!vQBC!vQ=C!vQ:C!vQ3!s]1D!sx=D!sx:D!sx/!wIAF!wI&E!wI@Ip+02G!sN$!wIHG!wIKH!wIVF!v/=G!v/:G!v/1!s[1H!s[:H!s[,!vbAJ!vb&I!vb@Mp+02K!sN$!vbHK!vbKL!vbVJ!uj:K!uj,!w1%!%g0'p+02Op+02N!uC$!sF%L!wI5M!#fa,wO1S4[!#dt%\!|E%1!uy$N!uS,!sc:1}O1S4]!sc&^!sc%!$=V-44!so'2!sq:!%Yd&M!t@F3M!t8&_!s[$g02bfS4`!tzJ2!#}E$4aO1S4b!sp&c!tM&O!sk0!sh:!#lP$IO1S4dO1S4eO1S4f!sp&g!ut,!#y&%g02d?S4h!uy0!xb'!zlAO!zl&N!zl@Rp+02P!t,%!zlGP!zlKQ!zlVOQ!yT1P!wX9PQ!y>=Q!y>;P!y>2Q!t&<!y0%Q!y'%!sM=!xe0Q!xe6PQ!x?6Q!x:%Q!x:5!t/1Q!uZ>R!uZ;Q!uZ2R!u39Q!uZ2!sM=!uZ0R!uZ6Q!uZ>R!uZ1!zlAS!zl&R!zl@Vp+02T!t'%!zlGT!zlKU!zlVS!wi>T!wi;T!wi2U!wB9T!wi2!sM=!wi0U!wi6T!wi>U!wi3!t,1U!t{2V!tT9U!t{2!sM=!t{0V!t{6U!t{>V!t{/!ydAW!yd&V!yd@Zp+02X!t%%!ydGX!ydKY!ydVW!w22X!vc9X!w22Y!sM<!w20Y!w26X!w2>Y!w21!t'1Y!tR2Z!tR9Y!tR2Z!tR6Y!tR>Z!tR,!x\A[!x\&Z!x\@^p+02\!t#%!x\G\!x\K]!x\V[!va2\!va9\!va2]!va6\!va>]!va/!t%1]!t%2^!t%6]!t%>^!#58+!wb?_!wb&^!wb@bp+02!v#$^!wbH`!wbKa!wbV_!v82`!v86`!v8>a!v8'!un&A!%2#4!uj$!x]&GQ1U!s`&cO!$dE&!$]4$K!s;1!$ZD$k!sS,!sH1!$N%&!s}/4!s}7M!s}:!sS'!sH1C!s}0!$eE$2eXS4i!sU+!tH1!t6%!si'!wx&!ss&G!s5,!$VK,!tl+2!sF0!tT-!u?3!uB+O!s>-N!s5,Q3V!s}-1U!|u&!sO+!s5+!$Me&!sn,!s$9!{LAd!{L&c!{L@gp+02e!t7%!{LGe!{LKf!{LK!z&-e!z&7f!z&:f!z&+f!z&Bf!z&7f!z&:f!xT+f!z&;Q!y}%f!y}@f!y}+f!y}1f!y}B!tO3!u:3!y}1f!y}1f!y}<f!y}1f!y}2f!y}?!wW1g!wW:g!wW+g!wWBg!wW7g!wW:g!v-+g!wWBg!wW@g!wW+g!wW1g!wWB!tO3!u:3!wW1g!wW1g!wW<g!wW1g!wW2g!wW;!~TAh!~T&g!~T@kp+02!vR&!~TGi!~TKj!~TP!yD%i!yf:j!yf+j!yfBj!yf7j!yf:j!x=+j!yfBj!yf@j!yf+j!yf1j!yfB!tO3!u:3!yf1j!yf1j!yf<j!yf1j!yf2j!yf=!w@4k!w@+k!w@Bk!w@7k!w@:k!uo+k!w@Bk!w@@k!w@+k!w@1k!w@B!tO3!u:3!w@1k!w@1k!w@<k!w@1k!w@2k!w@9!}~Al!}~&k!}~@op+02m!t3%!}~Gm!}~Kn!#EzM!yO-m!yO+m!yOBn!yO7n!yO:n!w~+n!yOBn!yO@n!yO+n!yO1n!yOB!tO3!u:3!yO1n!yO1n!yO<n!yO1n!yO2n!yO;!vi1o!vi7o!vi:o!u@+o!viBo!vi@o!vi+o!vi1o!viB!tO3!u:3!vi1o!vi1o!vi<o!vi1o!vi2o!vi7!}8@30!}8&o!}8?33p+031!t1%!}8F31!}8J32!#GfP4!t''!xx332!xx932!wO'!sH'!xx;!sP%!xx;!sD$!uR%2!xx0!s]%!xx=!tO4!te+!xx7!s>'N!s5,!xx9!sO,!s5+!xx/!sE%!xx5!vR13!vR:3!u%+3!vRB3!vR@3!vR+3!vR13!vRB!tO3!te+!vR83!vR13!vR<3!vR13!vR23!vR5!|JA4!|J%33!|J@7p+035!t/%!|JG5!|JK6!#E\PM!t''!xa76!w8+6!xaB6!xa@6!xa+6!xa16!xaB!tO3!te+!xa86!xa16!xa<6!xa16!xa26!xa7!v;47!tj+7!v;B7!v;@7!v;+7!v;17!v;B!tO3!te+!v;87!v;17!v;<7!v;17!v;27!v;3!{tA8!{t&7!{t@;p+039!t,%!{tG9!{tK:!#CRS4!t-&!vy&9!xJB:!xJ@:!xJ+:!xJ1:!xJB:!tO+:!xJ-:!xJ::!xJ1:!xJ<:!xJ1:!xJ2:!xJ5!ud1;!ud@;!ud+;!ud1;!udB;!ud+;!ud-;!ud:;!ud1;!ud<;!ud1;!ud2;!ud1!{-A<!{-&;!{-@?p+03=!t'%!{-G=!{-K>!{-P!ws%=!ws@>!ws+>!ws1>!wsB>!ws+>!ws->!ws:>!ws1>!ws<>!ws1>!ws2>!ws3!uD1?!uD+?!uD1?!uDB?!uD+?!uD-?!uD:?!uD1?!uD<?!uD1?!uD2?!uD/!z7A@!z7&?!z7@Cp+03A!t%%!z7GA!z7KB!z7K!wS-A!wS+A!wS1A!wSBB!wS+B!wS-B!wS:B!wS1B!wS<B!wS1B!wS2B!wS1!ta1C!ta+C!ta-C!ta:C!ta1C!ta<C!ta1C!ta2C!ta,!y4AD!y4&C!y4@Gp+03E!t#%!y4GE!y4KF!#ECL!vp+E!vp+E!vp-E!vp:F!vp1F!vp<F!vp1F!vp2F!vp/!t44G!t41G!t4<G!t41G!t42G!t4'!w|AH!w|&G!w|@Kp+03I!s}%!w|GI!w|KJ!~2Q!vC'I!vC1I!vC<J!vC1J!vC2J!vC'g02fo!s>,K!sw$Q2Wg02gVS4jO1g02hBS4kQ!s3'bS4lQ1S!s3$i@S4m!s3+^S4ng02jBS4o!s;'jmS4pg02kLS4qQ4qg02klS4rg02lLS4s!#|&$m7S4tQ1S!%;_&O2S4ug02mZS4vQ!sA%2EO2S4wO4g02nAS4xO7g02naQ!t;&Q4rO2S4yg02oCf0f2g0305S4zQ1eQ1lO2S4{!wM$eg030Of0f!vV$lO3dg031;!tM$Uf1O3O4S4|i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6!w[$!%fi&EO2f0i277__arith!sI$7Q2W!vc$Q!vk&Q!vf&Q!va&Q4n!uB,pQ!vM$Q4rQ!vC$!u{&1UO2S4}g031ZS4~!s<&3VO2S50O4Q4xO7Q4yQ4|!u-%!tz%!tq'!y7$!sS%1f0!td%O5!yf,!xm%!yO%!yE/!&N|$3WO!%WJ'32AS52!sH31!%fp$EO2S53!zw0M!sF/!t$-!$HO$!&>|+00!#Ru&!sl%4Q3\g032iS55!s\,O!&?l$pB0000i282Ha!|B$8Q!sW$!sh'n!sX0!t60!sR$!u6$!v,%6Q53Q51!tp&!u`,S5!%E+%S5!t''!tW%3V!tP,!tJ%S59!tM03WO2S5:!tA/S5!y|%!s%$2TQ4jg033MS5<g0349S5=!{u$34bS5>!xc$;O2S5?Q!s?$Q!s:%3|O2!s1'nO2S5@O3O3g035KS5AO2!y}'O3!z#'g0367S5B!t'%6US5CQ1Sf2O2S5Df1Q!s5%3O2S5EO4!zM'g0373S5F!zR8!s=:!{$?g037WS5G!uu$!'&U%2S5HQ4vQ!zz+S5Ig038:S5JQ4q!{zC!ss&1!ss+KQ4vg038\S5L!v^$wQ1<O3S5M!t-&O8Q!t$'!u99g039?S5N!uUTQ4}Q4~!ta'!vk$O!uK+P!u>BO!u{$K!ts'7!tsBQ!tn^H!#3+&5I!t6/!sw9!u/J!v|'S5QO7S5RO8O8O8!#46:i294__x!'+h$9i2:4__x!#;;$:i2;4__x3!s4$!|;-1Nf!#4I$S5!s3$3!|m&T!#3:&!#;E%f!xu$U!sV$f3!#;`/!{G%V!sd&!#;|'5VQ5T!#400!}i-9!s+$:!s+$;f0!#3Z/!&P$%!s2'!#<Y%QO1f5f6f7O6!#6_$i2<6__sat!#6o$<i2=!s6%1!s6$=i2>!s6%2!s6$>i2?!s6%3!s6$?i2@1H!s1$@!#=|2K!#=|0KO!%jC&p+01_Q!%Nr'3J!u~&S!}>%9cg03::S5W!s9%O2g03:ZS5X!s6%f1f0O4g03;:O3S5YQ!%N}&3!%wb$O!w,%ZQ4>g03<MS5[Q1<!%C//1uQ15f!#@_%S5\O5!vt%i2A1o!vm$Ai2B1r!s1$BQ1Q!t2,K!t2%Q!%X0-4!&2v$1O1S5]O2S5^Q4>!%J<+5!sgA4aO1S5_O1S5`O1S5aO2S5bQ4>!%z<+!shB!%X^'2S5cQ4>Q4H!sY=3y!sO%d!sO$U!sO=2!x/$S5e!tY$G!#V%'Q3;O2S5f!s`=5_!s`%g!s`$!%[]=!s%-4e!vb'!s$-2S5h!u@>q!sI%i!to&!%t&+HQ14!sB%j!vZ>:O1S5kO2S5l!tw63s!sh%m!sh:4bO2S5n!xX$v!sJ:2uO2S5o!sJ${!tX;PO2S5p!vI@v!v0/qO5!sl6UO2S5r!sl=w!sg,sO5!#IE+!s$/!#K[@N!#K[%M!#K[?Qp+03!#B4%!#K[F!&`O$!#K[EP!#K[JSQ1SQ!~u/PQ!~k$Q!~F,!~A%!~<6NQ!}r@NQ!}O@NQ!}5:NQ!|}:NQ!|m%!|\4NQ!|L%!{f4NQ!{V%!{@4NQ!{,%!zo4NQ!zd:NQ!zY:NQ!zN%!z%1NQ!yv%!yV?!sk-O!viAO!viAO!vi;O!vi;O!vi;O!vi;O!vi;O!vi;O!vi;O!vi;O!vi8O!viB!}?AR!}?&Q!}?@Up+03S!sN$!}?HS!}?KT!}?J!ud+Q!xxAR!xxAR!xx;R!xx;R!xx;R!xx;R!xx;R!xx;R!xx;R!xx;R!xx8R!xxD!si-S!vHAS!vH;S!vH;S!vH;S!vH;S!vH;S!vH;S!vH;S!vH;S!vH8S!vH@!|@AV!|@&U!|@@Yp+03W!sN$!|@HW!|@KX!|@SU!xWAV!xW;V!xW;V!xW;V!xW;V!xW;V!xW;V!xW;V!xW;V!xW8V!xWB!sg-W!v#;W!v#;W!v#;W!v#;W!v#;W!v#;W!v#;W!v#;W!v#8W!v#>!{VAZ!{V&Y!{V@]p+03[!sN$!{VH[!{VK\!{VSY!x6;Z!x6;Z!x6;Z!x6;Z!x6;Z!x6;Z!x6;Z!x6;Z!x68Z!x6@!se-[!ud;[!ud;[!ud;[!ud;[!ud;[!ud;[!ud;[!ud8[!ud<!zrA^!zr&]!zr@ap+03_!sN$!zrH_!zrK`!zrS]!ws;^!ws;^!ws;^!ws;^!ws;^!ws;^!ws;^!ws8^!ws>!sc-_!uI;_!uI;_!uI;_!uI;_!uI;_!uI;_!uI8_!uI:!z<Ab!z<&a!z<@ep+03c!sN$!z<Hc!z<Kd!z<Sa!wX;b!wX;b!wX;b!wX;b!wX;b!wX;b!wX8b!wX<!sa-c!u-;c!u-;c!u-;c!u-;c!u-;c!u-8c!u-8!y^A!%}`%3!%}`?3ip+03g!sN$!y^H!%}`J3h!y^Se!w=;f!w=;f!w=;f!w=;f!w=;f!w=8f!w=:!s_-g!tk;g!tk;g!tk;g!tk;g!tk8g!tk6!y$A!%z\%3!%z\?3mp+03k!sN$!y$H!%z\J3l!y$Si!vz;j!vz;j!vz;j!vz;j!vz8j!vz8!s]-k!tP;k!tP;k!tP;k!tP8k!tP4!xJA!%w\%3!%w\?41p+03o!sN$!xJH!%w\J40!xJSm!v_;n!v_;n!v_;n!v_8n!v_6!s[-o!t5;o!t5;o!t58o!t52!wl@4!%t`%4!%t`?45p+043!sN$!wlG4!%t`J44!wlR41!vD:42!vD:42!vD742!vD4!sY-3!sr;3!sr83!sr0!w6A!%qh%4!%qh?49p+047!sN$!w6H!%qhJ48!w6S5!v%;6!v%86!v%2!sW-7!sW87!sW-!vXA!%nt%4!%nt?4=p+04;!sN$!vXH!%ntJ4<!vXS9!uf8:!uf-g03=7S5tQ1SQ5rQ1S!sM,<f0!sL'i2C1z!t/$Cf0Q2Og03=SS5uQ2OO1O6!sZ,;Q2O!t%->4!v2'!u_$?p+04>!vA+8p!yM$7!v4-!u]$=!%YU%2EQ26Q!&zQ$2EO2dO3O!&?x7!sX+1P!sX,1P!sX'!&7L5!t2,5!t2-5!&{X$5vO!&/]7!s[,=!s[-=!s[&wO!&$P7!s[+4C!s[,4C!tj+E!sX=3!t5-3=!sX+I!t2>K!t2-K!sX+O!sX>!vP-4!vP+28!#z~0!&KP0!s5+3!+:U3!s$'S5xO1S5y!tG>S!tG-S!ty+V!sX>[!sX-[!ty/K!yn$!|T,!sd8]!sd-]!sd-!%UB3!sp$2!sr:j!tA&M!tAF3M!x--M!tA-4`!u#Gb!u#-b!ue/O!sd0!sa7f!sa-f!ub2!%FZ/!ub,!#3O+!s$5!tq3>!&J:;4>!&AO;4>!&9F;4>!&1w;4>!&'2;4>!%}#;4!%wV<4>!%rg$!zZ7>!%n_;4>!%cP04?!x'9>!%\1<!sY$!ym8>!%V$0!t&>!%Pq-!sM>!%L\-!sM,!sJ1!%L\:!tu,!x~?!#;k>!$]G%4!$]G?4Cp+04A!t?%!#;kF!$]GJ4!$]GK!v--@!{7=A!{7=A!{7=A!{7=A!{7=A!{7=A!{7=A!{7=A!{7=A!{72B!yd9A!{7>B!{7;A!{72!t&=!{70!sM=!{70B!{76A!{7>B!{7G!tA1B!xc=B!xc=B!xc=B!xc=B!xc=B!xc=B!xc=B!xc=B!xc2C!w89B!xc>C!xc;B!xc2!t&=!xc0!sM=!xc0C!xc6B!xc>C!xcC!#4r@!$e,%4!$e,?4Gp+04E!t=%!#4rF!$e,J4F!#4rUD!zr=E!zr=E!zr=E!zr=E!zr=E!zr=E!zr=E!zr=E!zr2F!yG9E!zr>F!zr;E!zr2!t&=!zr0!sM=!zr0F!zr6E!zr>F!zrE!t?1F!xF=F!xF=F!xF=F!xF=F!xF=F!xF=!&1i<4F!xF2G!vs9F!xF>G!xF;F!xF2!t&=!xF0!sM=!xF0G!xF6F!xF>G!xFA!#48@!$mA%4!$mA?4!v`$I!t;%!#48F!$mAJ4J!#48UH!zU=I!zU=I!zU=I!zU=I!zU=I!zU=I!zU=I!zU2J!y&9I!zU>J!zU;I!zU2!t&=!zU0!sM=!zU0J!zU6I!zU>J!zUC!t=1J!x%=J!x%=J!x%=J!x%=J!x%=J!x%=J!x%2K!vV9J!x%>K!x%;J!x%2!t&=!x%0!sM=!x%0K!x%6J!x%>K!x%?!#3V@L!#3V%K!#3V?!td$!u_&!#3VFM!#3VJN!#3VUL!z8=M!z8=M!z8=M!z8=M!z8=M!z8=M!z82!&>x84M!z8>!&@^:4!&@^1!t&>!z80!sM=!z80!&@,54M!z8>N!z8A!t;1N!wd=N!wd=N!wd=N!wd=N!wd=N!wd2O!v99N!wd>O!wd;N!wd2!t&=!wd0!sM=!wd0O!wd6N!wd>O!wd=!~tAP!~t&O!~t@Sp+04Q!t7%!~tGQ!~tKR!~tVP!ys=Q!ys=Q!ys=Q!ys=Q!ys=Q!ys2!&Ar84!&CE=4!&CE:4!&CE1!t&>!ys0!sM=!ys0!&CE54!&CE=4R!ys?!t91R!wG=R!wG=R!wG=R!wG=R!wG2S!ut9R!wG>S!wG;R!wG2!t&=!wG0!sM=!wG0S!wG6R!wG>S!wG;!~:AT!~:&S!~:@Wp+04U!t5%!~:GU!~:KV!~:VT!yV=U!yV=U!yV=U!yV=U!yV2!&F'84U!yV>V!yV;!&GV1!t&>!yV0!sM=!yV0!&GV54!&GV=4V!yV=!t71V!w&=V!w&=V!w&=V!w&2W!uW9V!w&>W!w&;V!w&2!t&=!w&0!sM=!w&0W!w&6V!w&>W!w&9!}XAX!}X&W!}X@[p+04Y!t3%!}XGY!}XKZ!}XVX!y9=Y!y9=Y!y9=Y!y92!&Jb84Y!y9>Z!y9;Y!y92!t&=!y90!sM=!y90!&L554!&L5=!tu,!};AZ!ve=Z!ve=Z!ve2[!u:9Z!ve>[!ve;Z!ve2!t&=!ve0!sM=!ve0[!ve6Z!ve>[!ve7!|vA\!|v&[!|v@_p+04]!t1%!|vG]!|vK^!|vV\!xt=]!xt=]!xt2^!wI9]!xt>^!xt;]!xt2!t&=!xt0!sM=!xt0!&Q+54!&Q+=!tu,!|Y?^!vH=^!vH2_!tu9^!vH>_!vH;^!vH2!t&=!vH0!sM=!vH0_!vH6^!vH>_!vH5!|<A`!|<&_!|<@cp+04a!t/%!|<Ga!|<Kb!|<V`!xW=a!xW2b!w+9a!xW>b!xW;a!xW2!t&=!xW0!sM=!xW0b!xW6a!xW>b!xW7!t11b!v'2c!tX9b!v'>c!v';b!v'2!t&=!v'0!sM=!v'0c!v'6b!v'>c!v'3!{ZA!&Tf%4!&Tf?4gp+04e!t,%!{ZG!&TfJ4f!{ZVd!x:2e!vg9e!x:>f!x:;e!x:2f!t&<!x:0!sM=!x:0f!x:6e!x:>f!x:5!t/1f!uZ>g!uZ;f!uZ2g!u39f!uZ2!sM=!uZ0g!uZ6f!uZ>g!uZ1!zlA!&P~%4!&P~?4kp+04i!t'%!zlG!&P~J4j!zlVh!wi>i!wi;i!wi2j!wB9i!wi2!sM=!wi0j!wi6i!wi>j!wi3!t,1j!t{2k!tT9j!t{2!sM=!t{0k!t{6j!t{>k!t{/!ydA!&Ld%4!&Ld?4op+04m!t%%!ydG!&LdJ4n!ydVl!w22m!vc9m!w22n!sM<!w20n!w26m!w2>n!w21!t'1n!tR2o!tR9n!tR2o!tR6n!tR>o!tR,!x\@5!&H0%4!&H0?53p+051!t#%!x\F51!x\J52!x\U50!va1!t;/!sM/1!va152!va551!va=!sV$!va+!t%12!t%23!t%62!t%>3!#58+!wb?!&CH%5!&CH?57p+055!s}%!wbG!&CHJ56!wbV4!v825!v865!v8>6!v8'g03?KS5zg03?lS5{g03A5S5|!$aW$55g03B<S5}!s[$g03CAS5~Q!%nP$1SQ2O!s/&!%X1'!s>&9!s50!%[Q'!s5%1K!vo$!sE,B!sE044!sE11M!s61!zM%!sF-O!s61!wF%!t,-8!t,1h!sE+WQ1S!z9$!s$:g03C^S60!s0$DfS61g03EjS62O4S63O3S64g03FoS65Q2Zg03H8S66g03HjS67!+3r0!s%j4>O1S68O1S69O1S6:O1S6;O1S6<O1S6=O1S6!sI$?O1S6@O1S6AO1S6BO1S6CO1S6DO1S6EO1S6FO1S6GO1S6HO1S6IO1S6JO1S6KO1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO1S6RO1S6SO1S6Tg03J3S6UQ1!sc$VO4S6WQ2TQ5{Q!v7$Q66Q!v,/!s^%XO1S6YO1S6ZO1S6[Q6UQ1!tC$\O4S6]!sh4UQ1H!+b-$6^O1S6_!s{,!si%`O1S6aO1S6bO4S6c!sh%g03K<S6dg03LES6eQ67Q!uD%fQ4:Q5]O3S6gQ!s?&!uX$hQ5a!%g9,eO1S6iO1O1S6jO3S6kO2S6l!to'dQ!se,!v:$mQ1!tz$3xO1S6nO3S6oO2S6p!t_+MLS6qQ6fQ5aQ4>Q6mO4S6r!sw'!s@$4:!s@$!uX$!uK%sO1S6tO4S6uQ2WQ5{O1O3S6vO3S6wO3S6xO3S6yO3S6zO3S6{!#9h%Gg03NUS6|Q63Q6VO2Q!s1&TO2O2eQ!~M,!s<$WO4eQ5z!tX$4Q6]Q6z!#;N$1G!s_'\!sj,[!sj8]!sj1cQ6yQ!%~B,57O1O2S6}Q!%~:058O!%~:759O1!#5e$!#5{%000S6~!%|T/!sO%:!%~,-pB0128S70!%~&:5:!s~2!sU$1g03OZS7!+id+!%ga$7!tz'!+i{-!s7%!sE$4!s4'v!tx275!us&2rO2S76!ul,2r!ue,s!s\'S7!&#/&7!&#/02r!uR5!&#/02sO2S7!&#/07;!&$M&dO2S7<!tL,3d!tL+3e!tL,=!s/'>!&$U0d!tL5?!&$U0eO2S7@!tL1AQ56Q58Q59Q5!tX+=O2S7B!tX-=!tX,>!tX,C!s/'D!tX1=!tX5E!tX1>O2S7F!tX1GQ72!#:H,!wz$H!sW'!+?#&2S7IQ!x9+34!x93JQ72!+mD17K!wD'9!sk,L!{>'!sH$M!sH'{!sv3Np+047!uR$4f4f0f1O2i2D1!&,|$DS7OQ54Q!uA$!s5$Pf5Q4zg03PKg03Q1Q!&-~%O2Q53eS7QO1S7RQ7Cp+04:!s~&9!s~%!sy'SQ54Q5:!sy'Tf:Q!s^%UQ57p+04=!s^&>!s^1V!tY$@!s^'Wf?!s^&XQ7=p+04@!s^&C!s^1Y!s^$!t>+ZfD!s^&[Q7!t>$C!s^&I!s^1\Q54!}k6R!}k+!sL$]fJ!su&^!w:'!sM,!#3R5S!~R/S7_Q1S!&6,3!&-e$!x7$`!&62'!&-GU!&%+%!&6O%!xy$a!&%7&7bQ!&-8HOQ!&6|'6^O2S7c!&,x+!&%n9!v`$9!tC$Nf0!tH&d!+|\$6^!#5G/9f0!v7&TO1p+05JO2!&#t&E8!&#T$7!&#f$Ei2F!s8'!&$0$Fi2G2z!&9k$Gi2H!sD&68!s8$Hi2I!s8'7!s8$I!sP'J!s>'!&%0$Ji2K!s8'!u9%K!sP'L!s>'!uW%Li2M!s8'!&%+$M!sP'N!s>'!u6%Ni2O!s8'!u6%O!sP'P!s>&59!s8$Pi2Q!sP'!uN%Q!sV-N!t4-L!tj-J!s+$!uH%Hi2R!sh'!sz%R!s+$F!s+$EQ!#<%+b!#<%+_!#<%7c!#<%0lQ6xQ6}Q6~Q70Q71Q73Q75Q76Q78Q79Q7;Q7<Q7>Q7?Q!#6j17BQ7DQ7EQ7GQ7HQ7JQ7KQ!#3w,7OQ7PQ!#3307SQ7TQ!~g17VQ7WQ!~C17YQ7ZQ!}w17\Q7]Q7^Q7_p-!%xI&!|h4B!{:$Df!&?z'O4S7e!|s_g03QRS7f!t#$H!&@6&2O2S7gO3Q4~g03R5S7hQ1SQ!s+%5O!&Cp&NO2S7iO3S7jQ!&DF+2Q5`O1O1S7kO2S7lO3S7m!&4|'!}l%g03RXS7n!&8%9S<S7o!sB7f4O6S7p!~SA!uD26jO2S7q!uD$!sB&!t~+4:O2O3S7r!&7y'!~vC!s+$:i2S4__p!&5r$S!wx,1GQ2kf!+tP$S7sQ2GQ2Gf0!vI$Q!v-%tO2Q1\f3!sR&2!tn$Q2kQ2Gf1!vr&u!tg$S7v!#B?1!&5=-Sf0Q1GQ5^Q2!&%],5aO2S7wO!#=C-!#BP%p!%>O$!uC$!#3X$E!|v-G!}B%!}N-G!}`-K!s8-!}~%M!s8-!~D%O!s8-P!s+$!~hT!s+$!~\2\!vG%!~W'fO2S7xQ5]O2S7y!s?-hO2S7z!uw$!#E2$2kQ7z!v|+7x!vr&{!#3@7l!#3@0pQ6wg03S`S7|Q!#TC-1S!t`&5^f0!t6+!sE+6nO2S7}Q!&0#%!t?$~O2S80!#=0%!,',$G!#TG-!#Sy&O!&[E+5!&o74!&k<'h!#Ib%!#Ua%!#Il%!#U]%!#Wn%!&kf+5!&kf'5!&kf4GQ1!'G:%!#IC$S81!#>D&!t&$;!#Hu,!st%!-UA+!&ug%5=!s8%Q!v$'k!%5f3!s%;1Q!#O~$!s$;S82!|F-83!#JY,S84Q2x!tF+1UQ1Vp+05!&_''!s5+Q1W!s?+!sV0Xp+05!-8v+!s5'!sV&!-8|&3PQ3TQ3X!s_-Op+05D!#AV'!s5'!&U785!&ZK%N!s5,!#B-/!sE$!s^7!&ZB05F!&>q'Q2~Q37Q3AQ3HQ!,#0%O!vA$!wE$N!vL&5!+d:/4!#PO/!&Ok$!#PL1!&O`95!&O`6!#PI4O!#PI4!#PF;!&OJ672!,0O0Q3J!#Jg,O!tN2!#=]4!#M1%M!uN/!s4$!#M-%N!u8>3M!u1@!sb0!tz$!#>Y,!#>q/!#>e+Q!#=V8!#=AD!#;X8!#;5F7m!s/'iQ7lO3!#;5$!&Je+!#;xN2zO2S86!#;x%m!&L]4!tu^!#<h&5]O2S87O3S88!tx]6nO2S89!tx&!#=\R!wm&!#9Y'7tQ85O2f!#71&kf!,3R$S8:Q7t!}]%!sR+u!u9&;f!#9f'f2!t_$Q!#=N:f0!}L-!#4{%f?O!#HY$7i2T7__sat!#I<%Ti2U!s7&!#I_$Ui2V!s7&!#=V$Vi2W!s7&!#JS$Wi2X!s7&!#Gp$Xi2Y!s7%!#K;%Yi2Z!s7&!#IN$Zi2[!s7&!#Iq$[i2\!s7&!tg%\i2]!s7&!vh%]i2^!s7&!tx%^i2_!s7&!tx%_i2`!s7&!tx%`i2a!s7&!tx%a!#<5'!#UP,Q80O2S8<eQ8<ei2b3CfZ!wp$bi2c3CP!}U%ci2d3CI!s3%di2e2CS!s2$ei2f3CZP!s3$fi2g7Rhold64!s7$gi2h5!s7$!s5$hi2i5Rbits!s5$ii2j5CTOT!s}%ji2k6Cflush!s6$ki2l3CWB!s3$li2m3Hwn!s3$mi2n3Hw!sM%ni2o3Csp!s3$oi2p4Rlf!sx%pi2q4Rpt!s4%qi2r4Rhv!s4%ri2s4Rnx!s4%si2t3Rpl!s3$ti2u3Rn!t,%ui2v4Rou!-f>$vp+01fp+02:p+01np+02Bp+02>p+026p+0!#w'$3p+04fp+04bp+03np!%e{&lp!+z20p+04!sX$1p+040!%`z'dOEQ8<e!#@w/1UO2S8=Q5u!x-,1S8>O6!xG&!#Bz/mO2S8?!s[$!|:'Q8?!|;&!#Bo8p!#Bo0rQ6vg03T>S8@!sN+!&2y0!s/+p+01PQ!#C?5R!s8/f0O!&We$C!#P1~!#P1xQ!#9S6`!&hoH5Og03UIS8AQ!&^8'!#6'@S8B!v]+f0!vV%1!s>$C!#5$,O!#3V$!#Jx~!#Jxp!,Q0-2nQ2Eg03V0S8DQ1Pg03VMS8E!#s9$8FO2S8GO2S8HO2g03VmS8I!sd,8Hg03WPS8JQ1QQ7LQ1N!sC/O2S8K!#Ci$!sB2!#AM$!t@$!#\V$8LO2S8MO2S8N!t8$X;S8OQ7LQ8K!s+$Ng03XdS8PQ7LQ7LQ4zp-0Q7LO2O3g03YJS8!&\-%Q1N!wv$i2w1x!x7$w!s9%!#UL$YoS8R!&_f$0O2O1i2x1y!sM$!sS&S8S!|i5Q4z!|R/O2S8TQ8HQ8Mg03ZMS8U!tK'!s%-2n!tW$!tR'!s18!sJ$Q1S!t/%g03[3S8V!t|+[VS8WQ2n!t|&4O2i2y1m!sc$yi2z1!#73$zQ2EQ2E!tt'EO2Q8GQ8LQ!tf88D!tfE!sJ$!tf+Q!ta'Q8WQ8D!t\,!tW%!tR&!x;$!sW&!xD%XQ8F!yl%\:S8Yg03\_S8Z!tY-EQ8E!tQ;Z!tK'Ef0O!#fa&wS8[Q4>Q1PQ8XO<S8\OBOBS8]O<O6!#5$k!#G~$!zT%^!#H%+8L!#H%'8M!#g5'8_!s/'`!#H//8L!#n138a!#H2/!{X%b!#H5-S8c!#6N+9!ss$4f3!#iZ/8dQ54Q!s]$!s5$ef4!#iC$8fQ8_p+04<!#6r&PQ7U!#7-%?!#6r&TQ7X!#7-%B!#6r&WQ7[!#7-%E!tB&H!tB1gQ7ZfI!t6&h!#7F%H!sR&N!sR1i!#kJ8W!|G%jO!#kM&8kfO!sx&l!#NS/W!#NS9X!#MY-S8m!#\o%!#8a=!&n_qv!#92+S8n!smX!#I@%OQ86O3S8o!s{$!&rl'0Q2qO1O3S8p!t6+qQ!#aK93O6S8rO7O7S8s!&p:+R!#I|G!#`L'!,Z|%f0O2S8t!s6&2kf0Q!,c:'S8uf!w@$S8vQ1QQ!&o$%!&l<&!#Ig2Sf0Q2|!#?~-4TO3S8w!tS$7i2{!#m$&!#H8${i2|!s8'!#H[$!u1%G!#:V,R!s8-!#<BX!#;|$Q!s8-!#<Bk!s+$!u&%{O4O3O6O8Q1dQ4kQ1@O1S8xQ8x!$7Z&?Q8xO1S8yg03]>S8z!#C^%6!$66%6|Q!$5S$7Q!$5Nj8O!$5N?!sE,!#]r$!s6,!#Y|$!sF-O!s61!#`D$!t,-!$5N6!sE$!$5NBQ60O3Q61Q62O4S8{!#cx$8|!#c_$1Q4>O4g03^?Q8x!zi%}!#a'&g03^aS8~f0O1Q6|Q8{Q6mO2O3O2i2}2b!#LX$}!#H;5r!#H;0!$/I'Q!#H;,7~Q4>!$8/-!s0'p+03I!#H=&!#cD+!#H>'!v9'!#H?~!#H?~^Q7_Q8BQ!#Fl$!uD$T!#Fm~!#Fm}!wd+8HO2Q8I!s80Q!#F=$!#:N%!#hd+S90Q1N!sc2S9!#fu%!sC4MO2S92O2Q8OQ90Q91!s+$2Q8P!s/$0!#F1%90O2O3Q!#F+2!#A5&NQ8S!z'7!#Ca&!#jS,8HQ8MQ!#A/q8^Q8`Q8aQ!#?m38dQ8eQ!#?Il8gQ7ZQ!#?108iQ8kQ8lQ8mp-0!s%5Q1S!s%62TQ4jQ5<!'3M/4<O2S93!s:'?Q!'3N$Q!'3I$!sX8=O2S94!'4;0!,Qw$O2!se$S95!sh+!'43&!'45+!#zE&!s+4!#zR%f7!$+Q%7O2S96O4f7!#zm+f7!sS5EO4O4f!s~8!sn$5O2S97!sl/S98f7Q5D!sv-!sW/6O2S99!sW1:!te+4O2S9;O4S9<O4O4S9=!#A|z!'3M&2JO2S9>!#@w&9?!#@w:9O6S9@O7S9A!'3Av!t\%4dO2S9B!tm$!#Ck'9C!$07F!sg&aO2S9D!sa+E!'5?[!u}::O6S9F!s[R;O6S9G!s[R<O6S9H!uqA9D!#F93pO1O3S9I!#h^+7O7S9J!'8>zv!':-&}O2!w=+K!uK;=O6S9LO7S9M!t_~!t_%v!t_-N!t_;>O6S9OO7S9P!t_w!#n8%!s+$!#mM$82O2Q7iO3Q7lO3S9Q!}B-o!u$-R!u$;?O6S9SO7S9T!u$C!vJA!$/\$LO2Q4~Q9B!tH+U!#L5/!s$/!#o?F!s+$;i2~4__x!#iu$~i304__x5pB0130i314__x!s\$31i324__x7!s4$!#Qu$Si334__p!s4$33i344__p3!s4$4i354__p!t$$35i364__p!t$%6i374__p!t$%7i384__p!t$%8!#:kM!#?p&f2O2S9V!#8{$W!s=%!/EW%9XQ1Gf1!sA%YO2Q1Qf:Q1Qf;Q1Qf<Q1Nf8!$Ed$9Z!#|T$S9[!#ON+8O2S9\f!sF$]Q1QQ9\f@O2S9!-d?&83!sJ%_fBO2S9`!t_$L!t=%a!to,7O2Q1Nf7!#Ol2!s+G!'?`1!s+$~pB113!sD$31!s+$!#U~$S!s2$3!s+$4!s+$5!s+$6!s+$7!s+$8f0Q2xQ2}Q36Q3EQ3DQ3CQ!$$6'Y!'O_'!$+4%!#M[,!#MU'!-7o'!sY+!#L|$Y!#Bf'Y!+T5$@p+02Hp!%RH&Sp+04Tp!%GC%5PO!#G<$!#GH${!s+$!#R,~!#R,~!#R,1!#Q}-8yQ!#Qp38|!$8g$!#Nl$Q!#N`+Q!#N[0t!#N[$p!#NU:uO4eg03_^!#NW$O2O6!s$/g03`?S9b!sZ/!$Wl%WQ6{O3O4S9ceQ9cg03aGQ5{!t/,6Q8{O!sU+u!s/'!$XU'!$X}%Q!$Y`+!$Zp%Q!$[c+W!$XX+!s$/S9df0O4Q!tg+6Q8{Q9dO4S9eeQ9eg03bVS9f!$da/8Q2FO2S9g!&2z658Q4!}Q$hQ4AO3S9i!sG52!}N$jQ2:O3S9k!sG6!~H$lQ4BO3S9m!t16DO2S9nQ4EO3S9o!sG6!tp$pQ4IO3S9q!sG6LO2S9rQ4OO3S9s!sG6QO2S9tQ5yO3S9u!sG6TO2S9vQ4VO3S9w!sG6\O2S9xQ!%%<&5!'}7%S9y!sS6^O2S9zQ!$y{6!$Zv%!sa${!vL6AO2S9|Q!$sx&!t6,}!t66_O2S9~!$no+!sS':0!sS6cO2S:1!$j`+!sS+2!sS6gO2S:3!$ji8!u8,:4Q3\O2S:5O2S:6O2S:7O2S:8O2S:9O2S::O2S:;O2S:<O2S:=O2S:>O2S:?O2S:@O2S:AO2fgQ9fQ9iQ:Afc!s1$kQ:@f_!s1$mQ:?f[!s1$oQ:>fW!s1$qQ:=fS!s1$sQ:<fO!s1$uQ:;fK!s1$wQ::fG!s1$yQ:9fC!s1${Q:8f?!s1$}Q:7f;Q9fQ:0Q:6f7!s1$2Q:5f3!s1$4Q3\f2Q26O4!s$?!v\,9gQ28!#_#+8!#_#k9O!#_#?!sE,!yJ+Q!#_#-!sF-O!s61!#9O$!t,-!#_#6!sE$!#_#P:BQ6f!%&J29h!v=&:BQ6h!sD4j!sD-m!sD4l!sD-7Q6RO1S:C!sL4n!sL+g03c1S:DQ6hQ6UQ3kO1O2S:E!sY4p!t#-UQ4HO1S:F!sL4r!sL1NO1S:G!sL4t!sL05xO1S:H!sL4v!sr1UO1S:I!sL4x!sL-T!sD4z!sD,:D!v0$XO1!s-$Y!u_%J!sY4|!sw-[!sD4~!v~1`O1S:K!sL3!#3E$!sL&b!sD43!tc33mQ6sO1S:L!tk%3mQ:LO1S:M!ts%N!si&3\O2!s$?S:OeQ:Oeg03d:Q:B!#6&%TQ5W!#eW$eCS:PO2S:QQ!'Y\$:PQ2EQ6fO4Q2TQ!s=/1PQ6h!s=525Q6m!s=6=Q:C!s=54CQ:E!s=53=Q:F!sT6KQ:G!s=6PQ:H!s=6SQ:I!s=6[Q6T!s=6]Q:J!u\6!'p;%6[!tt6MQ:K!sp6bQ6b!s=6fQ:NO4Q2WQ:Q!~`?O3O3S:RO3S:SeQ:SQ9f!y2$!#c_$OO2S:TQ1NQ!'\j1!s%~!s%eaO1!s$OS:U!sKE!s$AS:VO1S:WO2S:X!$K#%QQ7IQ1N!#90+!sE%YO2S:Z!sH'!$-a0!sH%[O2S:!-S}$QQ3R!sj$!#9V&6^O2S:]O2S:!#N8$!$MA'Kp!$Ph':_Q1N!s8,Q1HQ:UO1S:`O2S:aO2S:b!sc0!#:>&O2S:c!t>$B!t`0dO2S:e!sY0!#:b$!t>&fQ1N!s8,Q!t6%gO2S:h!ts1M!s[-i!ts$M!s[1jO2S:k!t81`!s[-lQ!$Ne':!'\W':V!wJ%mO2S:nO2S:o!tE1O!sh-p!#OH+!+?7&S:qO2S:r!s[0!#<S$!s[&s!#k~+!tz,tO2S:u!vg18!vg,v!vg$8!vg0wO2S:!#L|$QQ81!uC$h!s|1yO2S:z!#C$%{O2S:|O2S:}O2S:~O2S;0O2S;1O2S;2O2S;3O2S;4O2S;5O2S;6O2Q9fQ:TQ:X!$Q?/!u@%;7!$QB2!+?]+!$%m0!0,+%!#T2-S;8!$QE5=!$zh5;9!$QH;=O!$zh4;:!#u0h:!#u05=!#u05@!#u05C!#u05F!#u0%!$,p7UO!$r<-;;Q!$r51U!vw:V!uw/S;<!$,f~!$,f3!#`L%!$?r'8rO7S;=!$r?H!#kM$7j!#f$&!$+`RGQ83f0!$OZ$S;>!vL&7u!$+<:x!$d}/S!$Nz&!#Vn,!#y<~!#y<d;7Q;8Q;9Q!{F~!{Fh!z{%!zI$!zLs8!#plYOQ4vQ!$4>'Q7pO7O7S;?!zhI7j!$zl+:WO2S;@!zsQB0133!#eI,Qf!-oS%f0Q2sO2!'wl$S;AQ1NQ7u!t3$!{'5!#bc$f0Q2wQ84!{42!$m3~!$m3uO4Q9fQ:ZQ;6Q9fQ7IQ:Y!{H~!{H}!{Eqn!#6A%B!#nB+P!yzIS;C!#5r+8t!#5k$DQ5U!y^5S;Ef0Q36!#Dz'p+04Q!#5f~!#5f~!#5f~!#5f~!#5f~!#5fB!$CG'7gO3S;F!#5t/S;G!#5w'H!%0zLvQ!#5l'S;I!#5ob!$CD$32!$CD&;J!#5z&K!$C>$!#7-$L!#5|=35Q31!{J2!#5|~!#5||\Q;5Q9fQ7LQ:[!{^~!{^zQ;CQ;Ef0Q2}!$Gw/R!#3y~!#3y~!#3y~!#3y~!#3y~4rQ8q!#3>'!$-\+!~ic8u!~W'NQ!~M@2|Q2y!yv2!~M~!~M~^Q;!s/$3RQ:]!#AK~!#AK~!#AKl5PQ8r!$9~-!#AHKO!#P<,]f1O2!#AE9Pf0Q3!#q,+p+04M!#4J~!#4J~!#4J~!#4Js!#4Gr!$@vE!$7]%JO2S;Q!$={'!#@uN!%JfK!#WX1f1!/I4%JO2!$3~$!%Js4!#WT'3R!zM~!zM~!zM'!#4y%bQ;!#|6$_Q:ap+02A!#<2~!#<2~!$;@G!$NS1!$Nz/!$NQ-}!$NL%O3S;R!$NN3S;S!$NOC9;!$N91!$NE4!$M_$EO4S;T!$NC3!$Nb,!sS%9f2Q96O4!ss1O4!$MW|!$Ai'Q9@O7S;U!$Bm_!#LA%!$L4$!~<$VQ5OO3Q8A!s<&3jO2S;W!tC'!$D&_!u7$;V!#L^'X!$F{Y!$Ly<!$L^<!$LCB;WQ4vQ!$L01!$JL~!v{$w!$HJ'Q9L!t>~!t>&19!t>-O!t>y!#iT$!$U3'Q9S!#8wP!#ag%`!$K\+;Y!$J#$S;Z!$J2T!s+$~pB0130!s+$1p!$Ij,!#Gf%B013!$IR%!s+$!$IB%p!$I:U5Uf7O2S;!%|i$SQ2kf7f1O2f6O!#rR%f8!$I0$!$I'&Qf=Q!$H~&Q!$Hd$?!s0+A!s0&_fC!$HD&:`O2S;\!$H9C!s+/!$HE~Q3<Q3:Q39!#w{+W!#w{&;]!#vZ%WO!/@[-!$HRBW!%Nl'W!$HH$>p!-&b&bp+04Pp!$HR&Rp+04S!$HH/!#=~~!#=~peQ;!#xw$cQ:d!#WH~!#WH~f0Q3G!$$;'p+04O!#WH~!#WH~!#WH~!#WHv!#4?E!#B<44!#BE595O3S;^O3S;_!#B75`!#B77!#AC&8!s6B3!$h5%8O2S;a!$C@$!$iS797f8!$hp,;bf8!$iI$8!sM19!sM1c!sF+96f4!s@/d!$DU%!#BkX9?Q9FO7S;e!#BAlMO2S;fQ9B!#BA/LO2S;g!#BAmf!srJ!#A|S!#j>H;gO3!#y109H!#B,F!$euD!$d^D!$b~D!$bI,;I!$bI0!#??fi394__x8!s4$9!#?MG!~'M1QQ9V!|X%h!#?G+8f2O2f7O3S;i!#?J%9O2S;j!#?H&!#m1%3f9!#m0%f=!#aT$!$7L$N!sX+lf?O2S;mQ1QQ;lfAO2S;n!$+f+9O2fCO2S;o!t5$L!#@Y$Nf8!#mo%p!#?{O!#@%S39!#@/F!#@%/FQ3CQ;]!$:w%W!%gL,!#?lIM!#@^'!#;$+!#?u$Np!-JD%!'@a$!#?u,p+05NO!#9S$!#?z~!#?zvhQ;1!s/$fQ:gp+029!#Vz~!#Vz~!#VzP;_!#;=3q!#;='!${XD!$z>D!#69H!#8h&!$yD'!#4|CJ!#6T~!#6TXY!#6Rrp!#Nkv9W!#6@+1!#6@+rQ9[Q9]Q9^Q9`Q9aQ!#N%~!#N%S!$oH&;]!#4w[!#5a'!#4x/!#4s9!#Mo~!#Mo|kQ;0!s/$iQ:jp+025!#4s~!#4s~!#4sG!#d$E;d!#d$=!#cp@DO4S;s!%3n59:!#H-H!#c&D!#EDV!%0O-1:O2S;t!#61&!#`w@tQ4~Q!#H='!#GK\!#bcvg!#bc>!#^=&!#6N~!#6N];[Q1QQ9YQ1Gf7f6!#]e%!%$/27!0-m%!#^+&!#ES$7O2S;uf>!s:%;uf@!sD&GQ83!sD%vfB!#EC$6Q:`!%#\<S;w!#77~!#77>!$VZ$!#E:]!#77'F!#776OD!xU$!#72~!#72voQ:~!s/$lQ:n!#]{~!#]{zOQ;Pf0!$]J+WO1Q8jO2!s5,p+02=!$%1~!$%1~!$%1~!$%1~!$%1g5Q!#n[Wm!#n['!$$\UNf0!07E'Nf1!st$!#4[3!&?S%!$di'!%c_$!z00<!$$l~!$$l}rQ:}!s/$pQ:q!~o~!~o~!~o$;]!#7j+p+02>!~`~!~`~!~`~!~`t!~]Y!&WbN!,_Y,!~9CQ1SQ7dQ5S!}s/!&WF'!y'%5MO!&WF%!w9%!wE-!}[~!}[fuQ:|!s/$sQ:t!#MS~!#MS~!#MS'!#F+5!#[?+^Q!,gD8!#L~76!s65E!#o7>6!#nN-xf6!#o7$6!#o72!sM-f6Q9;!#nwb!%ND98O6O7S;y!#LaZCQ9@!#MG\KQ9F!sd]NQ9G!sd]RQ9H!#_3E!#Q`,P!#]Yn!#N'=!#MqDQQ9Vf6!$+7%X!$+m%Q;uf:!s0+<!s0&v!#MY$GQ1L!sX%GQ1Uf6!%M{K!#MBG!#M<<!#M0-!&Sa'!#M#-O2Q;]!#]GR!sm+!#M60!#]B3A!wZ$!$#\~!$#\~!$#\~!$#\{!#6]ER!#6]F!#6i899O4!#5q1!#6|3D!#6|<;!sb2!sn5!#78$E!#]]I!#65[@Q!%fQF!#l8~!#l87!#kn0!#59}!#\>,i3:4__p!#{d$:!ygN!$;a$!#5\$f8!%]^$!#\R$!#[7X!#[1H!s+$:!%[j8G!#4Q6!#57$!#[FP!#569!#[F~!#[F~!#[F1xQ:{!s/$vQ:w!$:C~!$:C~f0Q3@!%7o'p+04P!$:C~!$:C~!$:C~!$:C~!$:C?!$9Y9!#8|0!$8\1!s=-!#I96!$95$!#9@$6f8Q!$9q$!s:+;cf8!#HwK!$8Qg;V!%q$&UO2S;z!#~g$!$SaK!$S4\!$7tbW!$7t~!$7tb!#qF@QQ4~Q;z!u/&S;{!#<'+!$8Iu!s+$!$8Ar;hQ;iQ;jQ;kQ;mQ;nQ!$6|%Jf8O2Q!$6r~!$6rY?Q39Q!$O`f!#7W-!$OiBp+05O!$6r~!$6r}zQ3\Q9fQ81Q:yp+0!#Jz~!#Jz~!#Jz3!{8:q!#8;7!$$27!#7g'3!#Iu+!#8;598!$%I1!&49$!$7\~!$7\-!#7s&!$IF%~O2S;|!$HRa!$$,v|!$cjU!#7m~!#7m+!#7@-!$95~!$95o!$8z1!#7;$7O2Q!$`+~!$`+[;]!#7-[!#7p'!#7//!#7&9!$9%~!$9%x!%sn>Q!%[a,g03fLS;}!%sl%9!%slk:O!%sl?!sE,!%_Q+!%sl-!sF-O!s61!%^,+!%sl=!sE$!%slP;~Q6OO2S<0O2Q1NQ<0Q:!14O3Q;}Q;~Q6PO2S<!%Y>%<1!sO>QO2S<!#|F$Q<2!sO>RO2S<3!sO&3Q6^!sO;SO2S<4!sO&4!$ml$!sO8XO2S<5!sO&5!tI>YO2S<6!sO&6!sx>ZO2S<!&5A$Q<7!sO>`O2S<!$SO$Q<8!$$'$!sO8aO2S<9!sO&9!'5V-!sO2sO2S<:!sO&:!tI=:LO2S<;!sO&;!ul=:MO2S<<!sO&<!sx'!%sC>S<=eQ<=eg03gQQ;~Q!%s:$8ZQ1!w[$>Q5X!s4%Q6OQ:WO4S<?Q2TQ!s@0P!s@&@!s@4Q!s@&A!s@4RQ6^O4S<B!s@4SQ:`O4S<C!s@4X!st&D!s@4Y!sZ&E!s@4Z!s@&F!s@4`Q:mO4S<G!s@4aQ3VO4S<H!s@4s!st&I!s@3:L!tj&J!s@4M!sZ&KQ2WQ<>O1S<L!}x=S<!x4$NeQ<NQ26Q3\eQ3\eg03h[!#5$%:!#5$k;!#5$@;!#5$1;!#5$1;!#5$1;!#5$1;!#5$@;!#5$SQ<!{r$OeQ<OQ9fg03ieS<P!&77%:!v>&;!v>l<!v>A<!v>2<!v>2<!v>2<!v>2<!v>A<!v>TS<QQ5Xg03jnS<RQ1eQ6oQ2ZO4S<SO4S<TQ1QQ!vN-!sU$Q!sP&k!sP&UO4S<V!sP?g!sP&!{W$X!sP?eQ!'nx%PO3S<YQ1lO4S<!sc$[!s^EPQ2VO3S<\!s^&]O4S<^!s^D4bQ5kO3S<_!s^&!}5$a!s^D5kQ6nO3S<b!s^&cO4S<d!s^BhQ5a!'rP$<e!s^&fO4S<g!s^E]Q6jO3S<h!s^&iO4S<j!%t?$<kO2S<lO2S<mO2S<nO2S<oO2S<pO2S<qO2!'2%6QQ1]Q1GQ7}!-b@$<r!&Bf%CQ!%S&$<r!%tY/<O1O2S<s!%tY2=!%p`9>!%tY5<t!%tY5?!%tY5<u!%tY;?!%tY5<v!#SZh<!#SZ5?!#SZ5B!#SZ5E!#SZ5H!#SZ%8kQ7^Q8m!%Tq:TO3S<!&uj%!#FC$!#FO,!#H5~!#H5]S<xQ<sQ<tQ<uQ!wG~!wGp!#Of+!$9lT!%T<,!#VCH!'G|&!-mL+<y!%TtX;NQ!'Gt&6n!-z?%S<z!#P~3!%Tu>TO4S<!&Q;$!#O1~!#O1r8=Q!'AJ$!#F?&!&{^$<Q!'AJ$<|!'B#$<}O2S<~!vE%Q<|!vF-=0O2eg03l5S=1!s_$oO2eQ1ep-0g03m;S=2!#6k%<SO3g03mXS=3!#74,g03n]S=4!sL-S=5O4Q!sv%=5O2n010!s#$20101eQ<TeQ9fQ<VQ<qQ9f!u2&7wO2S=!$0Y$!'bQ,6j!tz+7!|b~!|b}!|_ZB!|_I!&$p%!|e'!'R\%aO2S=8O3S=9!|m'=:!$N|O;D!yi+f!'fv%=;O2S=<!|g5!%rH4!xs$=!t'$!#7Z~!#7Zp=>!#7Z~!#7Z~!#7ZYH!#7ZQ!'oL&!#7Z+=?!#7ZYK!#7Z+!~>,@!#7Z=!%px4SO4S=!$;L~!$;Lu!#_H%!#7R1hO2S=B!|s&CO2S=D!#5\%=B!v>/EO2e!#6U%6k!#7M'Q!#7H+UO3Q!#7C/Q!#7>+UO3S=F!#7>+F!#7>5V!#7>$XQ<p!#7>,~O2Q!'YB$3WO2!#7&~!#7&~!#7&V!&8tPr!$^dV!&8c+v!&8cHU!$1A~!$1Aw!#6S~!#6S~!#6SX!&7VI!'he%M!yJQ!#6E2AQ1GQ8;!/?Q,!#Fo8!&733U!%tf~!%tfy!#685fO2S=G!&p]$!'a0&=GQ5]!#62%!#6/,g!#6/6W!#6/=WO3S=H!#6/+H!#6/5X!#6/$[Q<o!#VE9!#VH&!'cd/PO2S=I!#7|%!/6T%7MQ1!/Ju%o:S=K!tc&;Q28f0O1g040:S=LQ2GQ1P!'cr$1S=MO!231$!#UL$!#WG&!&Sn$!t$3Q!s{+:Q2:!&t'$1lO3S=N!#7}~!#7}~!#7}W!'O'-!$#A8!/@?B!#AH+aO3S=O!#AK1P!#8RQ!'OT+!#AJ%!y7%Q!y7&R!~:7Q8!#Xa~!#XauQ9fQ7MQ=N!z$~!z$z!yz4!$0J%!z#+!#>\F!+DK&!y-;Q7M!/SS&!vO%!v[-!xA~!xA_g040ZS=S!#3\+!#58&4>Q!#^@~!#^@~!#^@e=P!#]`[=R!#=]:Q!#]6~!#]6vQ8Jg041jS=T!'IW&Q4!$f/&!&le%!#5?$UQ8Q!#x4%=TQ8EQ1Gg042DS=V!s`+!sX'!'in%!/`o'=W!'hu,!#3a~!#3a~!#3a[u!#3aH=U!#3a~!#3avO4S=XQ1=!#C{%!#3_'5[Q1<f0O2S=Y!#ph$=Y!#B:/8FO2S=ZO2O2p+03Nf1g042fS=[!sq9!yZ$\O2S=]!st$\Q=ZO2S=^!#Ar$!s<,IO2O2S=_Q8OQ=]Q=^!sB,!#Cb/!'Vd,PO1S=`O2S=aO2Q8RQ=]O1!'W:@=\Q=\!{K&!te%bQ=ZQ=a!'sj82k!'uREk!sS&!'sj42k!'sj8S=!2=,-!vy+TQ8FQ=`Q8\OBO<O6f0O4Q=_!#u`/?!}L%d!#u`2@!#u`9A!#u`5=e!#u`5B!#u`5=f!#u`;B!#u`5=g!~si?!~s6B!~s6E!~s6H!~s6K!~s&!&k;7Z!&k;/=hQ!&k;1Z!vw:[!&k;/=i!yH'!#:w2e!$|fY!%,3C!+;{,S=j!sVBHQ4vQ=!&kk&!$H6-!tL9!swI8o!sw+S=k!$GCH!|k'QQ1G!'vn$!%9o$2k!+_T&=lO!$8G&G!%XZ$S=mQ1Nf2Q8:!#3+$n!$F+4f0!#3x%OO2S=o!|e+fMO3S=!/rm$!#7E~!#7Eoi3;3Hx0pB213;O2i3<2HxpB013<!#3|$O8O4!#tO1QQ!#t1-!vh%q!%=r'!#Q]98Q<}O1Q!#RF/e!#Ta1<YO4!#U14Z!#U1=ZO3S=r!#U1+r!#U15[!#U1$^Q<nQ!'+P-=IO!+S^32V!#Vn'!sO'P!s;$S=s!uK8=IO1S=tQ3}!#T2'u!#T2~!#T2~!#T2y!#MjE!#36'S=v!#T_I!+J`%!wa$w!#o41!#TdW!y'&QO2S=x!#To'!y#-!#Ti~!#Ti~!#Ti1=sQ=u!#H-~!#H-~!#H-Z7a!y}$w!#H-Cs!#H-~!#H-vQ!#Td,=IQ3}!$&9~!$&9~!$&9`=v!$%KR=x!~/6!$9U~!$9Uv!$9R~!$9R~!$9R~!$9R&=!#8s&3;O2S=yO3S=z!#qbf!$9]%Q=Q!t%$!#qj?!#[3~!#[3zQ!#[-,3}!#[-0!vj%{!#[-4Q!#[%5=WQ3}Q3;!#Qg%!sb%|!#Z|~!#Z|~!#Z|b=y!#9tC{!#Z|~!#Z|z}!#Z|+=IQ!#Zl0=IQ8E!2T2$=~O2S>0!#Zn,Q!#Zi'=I!#Xr$>1!#Z#%>0O2S>!#HT%!s<+!sw%3;O!$_Q$>3Q8OQ>1Q>2!sJ3!#Y+,3;O1S>4O2S>5!#Z[$>1!#Z[H=bQ>0Q>5!#ZP_=c!uT$I!#[Q&IO2Q=~Q>4Q8Y!|Q&!#Zd%!+NY>[!|W&=|O<S>6!#ZT,>3Q=dQ=eQ=fQ!#Xe~!#Xef!#XB$!#Wh~!#Wh5=!#Wh0!#WeGz!#We4!#VtVQ=l!#Vu-Q=l!z{+Q!#VX6Q!#V<~!#V<vp!#V5%p!#V/41!$jl,=q!#Sp'<|!#Sj2!#S_:!w;$LQ2GQ2VQ1PO2O1!#V9>\!#V96]!#V9=]O3S>7!#V9'>7!#V95^!#V9$aQ<m!#V9/!#V1-4bO2S>8!#VJ45kO2S>9!#VM0!$_1$2S>:!ul8>8O1S>;!$'Y,><!#VM~!#VM~!#VM~!#VM@!#U{1!wh%=O3S>!+;B'>?!#VfO!wz%@O3S>A!#Vij2kf!yT'BO2S>C!#Vs'!t<%D!#Vv~!#Vv~!#Vv8>:Q>!#D$~!#D$~!#D$[>=Q4~Q>@!#D$B>:!#Vv~!#Vv~05:Q>8Q4>!#Vv~!#Vv~!#Vv`>?!#VvR>C!#Vv~!#Vv~!#Vv~!#Vv~!#Vv~!#Vv5>>!$>L$>E!#Vkn>BQ1P!#Vk~!#Vk~!#Vk;!$+I->8!#PK1>8!$+3$>F!#PC7>8!#PC%G!#PC&!sS$H!#PC%G!#Ow+>8!#Do$2O2S>IQ8OQ>GQ>H!sJ3=`O2S>J!#P3%G!#P3LFQ>J!#P3b>8Q>8!#P3%>8O2!$'$6>I!#OR~!#OR~!#OR~!#OR,>>!#ORS>E!#ORi2kf0!#CU%K!#O\/>K!z<+!#O\~!#O\~!#O\W!#OT$!v0%L!#Og-!#F]$M!#M/,!#L|:L!#Oj'5k!sp$!#Oj@_!#Oj6`!#Oj=`O3S>N!#Oj+N!#Oj5a!#Oj$dQ<l!#Oj/>9O2Q<r!#O@'!%-k$2S>O!uB99O1S>P!#~g,>Q!#O@~!#O@~!#O@~!#O@@>A!#O#'RQ<y!#N<]>DO2S>SQ<z!#Mx~!#Mx~!#Mx4OQ>Q!#Mx~!#Mx~!#Mx[@Q4~Q89!#MxCO!#Mx~!#Mx~05:Q>9!#}p~!#}p~!#}pc>R!#MxSS!#Mx~!#Mx~!#Mx~!#Mx~!#Mx~!#Mx6AQ=yO3S>T!#MxoD!#}e~!#}e~!#}e>!#wE->9!#Mx29Q!#w=$U!#Mx89!#Mx%V!#Mx&UO2S>W!#C;%V!#MT,9!#w=,XQ8OQ>VQ>W!sJ3!#w,$Y!#Mx%V!#MxLUQ>Y!#Mxc9Q>9!#Mx&9!#w,'!#vL0X!#Mx~!#Mx~!#Mx~!#Mx-A!#MxTT!#Mxn!#J[$Z!#Mx0Z!#vV~!#vV~!#vV`>MO2Q=0!}E&!#K>9M!#MZ'6n!v\$!#MZ@b!#MZ6c!#MZ=cO3S>[!#MZ+[!#MZ5d!#MZ$gQ<k!#MZ%!%B}45]O2S>\!#v,0!%Tx$2S>]!uS87wO1S>^!#v,-_!#Mk~!#Mk~!#MkW!}y:!,LY<;GQ!,KH%>`!$YQC:!#uzI87O3S>a!#uo^1QQ!,L:$;!/b~$2S>b!y>$<Q!#ul'!xw$c!#ul;!%=r%!%Dk1>d!tB$!#O/~!#O/t]Q>_!#O/~!#O/~!#O/Z=8Q4~Q87!#O/C]!#O/~!#O/~05:Q7wQ4>Q!%J?~!%J?~!%J?~!%J?+=9!#pO%e!#IUf!%J?%Q=;!#pOE!%I}~!%I}v!#pO/7w!#IU17w!#pO%f!#IU&M!#IU-7w!#IU%g!#IU&fO2S>h!#?6%g!#I1+7w!#pO,iQ8OQ>gQ>h!sJ3!#pO$j!#IU%g!#IULfQ>j!#IUb7w!|k$z!y^$w!#pO9i!$@{~!$@{~!$@{~!$@{-9!#IUTe!#IU4!$qb_;F!sw+S>!#JF\aO2S>!$Av0>l!#q@+1QQ!$qb&7s!{?%m!$qb7=o!#?:'fMO3S>n!tM$!#Jj~!#Jj~!#Jj4!%Uz-!#BB$o!#qQ-!#HH8=C!#qQ+]!,a&%!#Ju>e!#Ju6f!#Ju=fO3S>p!#Ju+p!#Ju5g!#Ju$jQ!&I>$!#M-+\O2Q=7!#Jd+]!-M3$>q!#M98\O1S>r!#qQ-s!#Jd~!#Jd~!#JdW!#J%D!#qQF!-]K'>tQ=?!#IvQ!#Id$!x,&cO2S>uQ=@!#qQ7!#IH~!#IH{qQ>s!#IH~!#IH~!#IHZ87Q4~Q7q!#IHCq!#qQ~!#qQ~05:Q>\!#qQ~!#qQ~!#qQdt!#qQSu!~/6!%r>~!%r>v!#Nz~!#Nz~!#Nz~!#Nz&>a!#qQ%v!#Nzn>c!#qQE!#Nz~!#Nzx!#qQ-\!#qQ2\!#qQ%w!#Nz7>\!#Nz%x!#Nz&wO2S>y!#C;%x!#q,,\!#qQ,zQ8OQ>xQ>y!sJ3!#qQ${!#Nz%x!#NzLwQ>{!#qQc\Q>!%F'&!#CC$!#qQ5z!#qQ~!#qQ~!#qQ~!#qQ-a!#NzTv!#Nz4!#N1]]O2S>|!#N10|!#qQ+!#Mw6Q!#Me~!#Me~!#Me;!#FB%oO2Q=E!}E&!#K>9o!#qQ+j!v\$!#MZ@h!#MZ6i!#MZ=iO3S>}!#MZ+}!#MZ5je!&_n7g043M!s|/!&VF$!t#$O2S>~Q<SQ2TQ>~Q<U!s/'W!s/'Z!s/']!s/'`!s/'c!s/'f!s/'iQ2WQ>~!&M&6S?0O4S?1eQ?1g044Wp,2fxQ1sg045dS?2Q6AQ2TQ1eQ2Z!s/7WQ1e!t#'S?3!s@$?Q:PO1g0472S?4Q6m!&Nd%!s>%Q?4Q6t!&Ng%!s9%!sg%S?5Q:RQ<MQ?0p+05<!&OA%!&QE^=!&QE@=!&QE1=!&QE1=!&QE1=!&QE1=!&QE@=!&QEFS?6Q60!&QF$Q1y!/L6%;Q1{g0488Q6UQ1~O1S?7Q2TQ:PQ67!%'K$!s4&UQ2B!s4,f!sK-|!s=,7Q3}!s4/4;!s40<!s40=!s4,h!s=,68!s=,m!s/'t!s/'_!sO-!st06=!s40>!s40?!s40@!s4,T!s/&:J!s/'I!sO-D!sO+:E!s/'K!sF'b!s8'H!sX-I!sX,N!s=-K!s=,G!s=-M!s=,FQ2W!zb%3!s$aS?8Q2Tg049BS?9g04:IS?:!&R3%3}!,RG'?9Q!s=&aQ4>!,Ru'!s=&mQ5k!sT$[!s=24b!sT$J!s=21P!sT$T!s=3U!sT$!,SK%?9!uU1S?;Q3mQ:!u}&<>Q!&cH'!&c7'!&b~'!&bm'!&b\'!&bK'!&b:'!&b%'!&ap'!&a_'!&aN'!&a='<KQ!&aF13nQ:!,XW%!s=0!%4;%!sB8o!s=9|!s=9}!s=84;!s=9<!s=9=!s=9>!s=868!s=99!s=9:!s=9!to96!to96!to96!to:?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=%!&iI>!s$c!tB$RQ6o!s/'k!s/'g!s/&<Y!s/'\!s/'_!s/'b!s/'e!s/'hQ2WQ<R!#3,2<!t<,!#@I$<RO2S?=Q!&`E$!t>%6o!uz%!s=3kO!#4'$=!s|%Q?<!sn&!s%%:PQ1SO2S?>Q8ZO2S??Q:PO2S?@Q5XQ!s4$!s/$>Q8ZQ5X!sV%!/Sy$O4!$3v$6t!tH&!sYC5a!sY+m!td&@!ub&9S?AQ9dQ4zQ5Wg04;PS?BQ4k!,{5$2S?C!sy$!s9+Q!sU$O4S?DO2Q1RQ?Cg04<ZQ1sQ!#B+$1lQ?3Q?5g04=\Q1y!#A&$g04>iQ1SQ?6O2Q?0O5Q!,|B&8Q?DO3dQ4{Q4zQ1=Q28Q1yO1S?EO2f4f3f2f1f0OL!/dP-g04?IS?F!&lO%=!&lOk>!sE,!#B06!sE,!#B0$!s6,!#B0$!sF-O!s61!#B0$!t,-!#B06!sE$!&lOP?Gg04@OQ?AO1S?Hf0!,m7$!6Rc&Q!6R^$4ATg04B]Q:Rg04CfO2Q?HO2O2Q2ZO3S?I!sT$!/fp,?f1!/fp1B!w=%DjS?J!#IO%<Q?GQ?AO4!/i#4=!#Co%<!/i#38Q6|Q!u+$Eo!u+&KO2O1g04G2S?LQ?G!s_$g04H:!sG&MO!/io$!/v`&i3=1RpB01!/TB$!/jX,!y%+>!y%l?!y%A?!y%2?!y%2?!y%2?!y%2?!y%A?!y%VNQ!xw0!xL5@!xL8Q!xG+=Q?N!xG:!4;1%5=!xG:NQ!x=%Q?LQ?N!ss&!x-3!x%%!/oY@?!t7&>!/oY?B!uE$!sN$O!/oYF!6LzGp+05!6L}K!z51@!z5lA!z5AA!z52A!z52A!z52A!z52A!z5AA!z5VO!z5CB!z5B?Q?O!z5:!1CI%5?!z5:O!z5/!|v%!z55!wp0A!wplB!wpAB!wp2B!wp2B!wp2B!wp2B!wpAB!wpVPQ?Hf1!wp62f3f1O2!wv&C!wvB@Q?P!wv:A!wv&@!wv1!-$]&?P!wv/P!ss&!wv1!~}AC!t/&B!~}@Fp+05D!vE%!~}GD!~}K!6LNJ!z,+C!z,lD!z,AD!z,2D!z,2D!z,2D!z,2D!z,AD!z,TQ?Hf3!z&86!z&-F!z&BC!vf&D!vflE!vfAE!vf2E!vf2E!vf2E!vf2E!vfAE!vfTS?Q!|{:!1DJ%5!1DJ14!|{'Q!|{/Q!sP%!|{4!wd47!wd-G!wdBD!wd&E!wdlF!wdAF!wd2F!wd2F!wd2F!wd2F!wdAF!wdVR!wd:E!wd&D!wd15!wd'R!wd/R!sP%!wd0!#5_@G!t,&F!#5_?Jp+05H!uQ%!#5_FH!#5_JIf1O2S?S!#5bE!yv29!yv$!s`2!ym1G!ym&H!ymlI!ymAI!ym2I!ym2I!ym2I!ym2I!ymAI!ymVT!ym:!1Be%5!1Be18!ym'T!ym/T!sP%!ym2!w0-H!w0&I!w0lJ!w0AJ!w02J!w02J!w02J!w02J!w0AJ!w0VU!w0:I!w0&H!w019!w0'U!w0/U!sP%!w0-!}uAK!t'&J!}u@Np+05L!uO%!}uGL!}uK!6OsJ!y?+J!y?&K!y?lL!y?AL!y?2L!y?2L!y?2L!y?2L!y?AL!y?T!y<:!1@U%5!1@U1<!y<&!vT%L!vTlM!vTAM!vT2M!vT2M!vT2M!vT2M!vTAM!vTTS?V!|5/V!vI%!|50!vp3M!vp&L!sH$S?W!vs+!#a[$~O1S?Xg04I>S?YQ!s%1!s_%28Q8=O1S?Zg04JAS?[Q!2t^%!uL'!uF%!/eT%O3Q=tQ?[Q3}!w,&!s?%3Q>;Q!sb,!w7'!w1%!sb,>P!sb'M!sb0^!sb&!wA%!s=+r!sT'O!s=/!v+%S?\!$4]+!v7$!uu3!yj+M!yjlN!yjAN!yj2N!yj2N!yj2N!yj2N!yjAN!yjV]Q?7!yj+]!xb%?;!yj>!2yI%5!2yI$S?^!vs+>Q?XQ!y]8MQ?ZQ!yP;!/k+%S?_!yS5!sB$S?`!yVA!sh+a!yY5!sh&b!y\5!s@&c!y_5!s@&d!u|+!#8'$ef0O1Q?\Q!20%$8=!wo$!v>3!4_y%5!4_y1?!v;<N!&w}%!v?<P!|i;P!|iEP!|i;P!|i9P!|i9P!|i0!|d$!/YH-!&O@%!|t%!y#I2:Q!x_+!xM'!x,'!ws'!wa'!wO,g04K>S?eQ16!vQ$16f!6<8&RQ16f2O1f1!#_$$RQ1SQ5[f3f2O2!s/%!u:$S?f!x=%!sI,!/jf$!s/$!/8:$!ss%3O1!sA$!xm&S?gQ?!-ma$6f4O1!t$$!sB&g04K\!#pu%3f0n20!$7L&12!s-%0i3>2b!#f6$>i3?2b!'vb$?!vk$zS?hQ!uM4?gpB113>!s+$?pB1!sO$if0Q1<Q23Q1<Q1~!4g}$?jQ?X!&j0&~O!/|u&!35]$?j!uU$!s1$XO2O3d!''y%@S?k!#@^&!su,Q2i!s2%O2dO3Q?XO3S?lQ7|Q1=Q?!$nm$!{\3Q!{\&P!~t&m!xs+Af0!xr9P!xr$!{Z:R!{Z;R!{ZER!{Z;R!{Z9R!{Z9R!{Z0i3@1b!wx$@f1Q?jf0!{X+!u}-!1N2%5!1N21@Q?j!u{9O!u{?Q!u{;Q!u{EQ!u{;Q!u{9Q!u{9Q!u{0g04L@!#HY=!3$t%5!3$t?5Up+05S!t+%!#HYFSO1O1S?n!#H\F!3$wES?ofAQ9f!#4^&!zi-!tv1T!uI$p+05P!tv+S?p!ts-2f!2+^9f!2+[%!u:+!1N~5f!2&1&C!s>5!2-8'!u[02fC!#\@,S!ua=Q?hQ!#3-1y!#3-%qQ?!/bT&1y!#3-2q!#3-+E!#3-1r!#3-0y!#3-,y!#3-%EO3S?sQ5tQ1=Q?q!#3-7Sf0!y?&!y7/C!#8w;R!|-?T!|-;T!|-ET!|-;T!|-9T!|-9T!|-0!~~%Q?kQ?l!u~'j!u~8TQ?q!v-$!#6-%t!v&+D!#6-:S!v%?U!v%;U!v%EU!v%;U!v%9U!v%9!s=&S?u!v+2rQ?s!#94&E!v+8U!y+%T!y+1E!#64;T!v%?V!v%;V!v%EV!v%;V!v%9V!v%9V!y+6f3Q?q!#9+,!xa/!u_$!vU'f0i3A4Hms1pB213!$^R$@Q?Xf0!3O$%@Q?E!s3/peg04LZS?v!#3H'5vQ2ReS?wO2S?x!#L\/Q!#L\kR!#L\@R!#L\1R!#L\1R!#L\1R!#L\1R!#L\@R!#L\Sg04M8S?yQ?8Q?w!xW$1Q2:f=Q?wO1!$5S&:O2O6!#5D%?x!#8%$!vx+BQ5w!vx%zO2S?{!vx0R!vxlS!vxAS!vx2S!vx2S!vx2S!vx2S!vxAS!vxTQ!vs&z!vs&?nf>Q?z!vs+?n!vs/{Q?n!vs/CQ2j!vs%|O2S?}!vs0S!vslT!vsAT!vs2T!vs2T!vs2T!vs2T!vsAT!vs\|!zh'Cf?Q?|!zh,C!vs/}!#?/$!/:K,fD!#@'9D!#@'1!1a-%S?~!sM3!#@-&S@0!sA3FO2S@1Q2PO3S@2!#@72F!#@7,!1ad5S@3O2S@4O2S@5O2f2Q9fQ?~Q@5f1Q9fQ@0Q@4f0!s1$2Q@3!#95%!#Cj%!#AV$1=!t=%f0!tS$!#6d$p+01DQ@1f<Q2F!vF$eQ2SQ2FQ!7hK+XO3S@6!#Ab%6!u0%f>f1g04N=f1Q@6Q2YQ4{f0O5O2i3B2Hk!t+$!05k$2!$_H&i3C2Q!#7K$Ci3D3Q1!s3%Di3E3Q1!&{Y$E!$b7$dQ1>Q?oO2e!#7{-!s2%i3F4__rc!s4$F!t8$Ai3G4Hinv!s4$G!'0i$n211100001012!#Pm%!t`$@i3H4Hfr!#P`$H!sTEI3H!7i^$3I!sSC!#GZ$!sL'0!sL-12w000i3J1!uJ%Ji3K4Hsok!s4$Ki3L3Hfb!s3$Li3M3Hv!s3%Mi3N5Hpins!s5$Ni3O4Hsc!vM%Oi3P3Hs!v&%P!#lg@7!#K4%6!#K4?:p+058!sN$!#K4G8!#lgJ9!#lgFei3Q3P!$k>$3Qi3R3P2!zi%R!vr+0!wm;S3P2!#V0$S!wG7!sS1T2P!xA%T!sREU3P1!+sP$U!sSEV2P9!sR$V!sREW3P1!sS%W!zDEX3P2!+Ow$X!sSEY3P!$nv$3Y!tUEZ3P!+Q9%Z!t$E[3P2!sS%[!sSE\3P1!sS%\!tUE]3P1!s3$3]!sSE^3P2!+Rw$^!sSE_2P!y/%_!sR?2!sR$`3Fd!|k%`!sY$`i3a2F!xm%a!uhEb3F1!z}%b!sSEc3F!xA&c!sSEd3F!+f9%d!sSEe3F4!vj%e!sSEf3F4!uW%f!sSEg3F5!uW%g!sSEh3F7!u&%h!sSEi3F8!tU%i!sSEj3F9!tU%j!xnEk4F10!w/%k!sTEl3Fs!#9@$l!tV?!#:0&2g!s_$!0HX$!u0+0!#4U;m5Routp!t/$m!sUC!s+$v!u&En3Rin!sy$n!sSC!s+$t!sLHp!sLHq!sLHu!sLHr!sLHs!sL?!}}%o3G!#9=%oi3p3G!#9=%p!wfEq3G!#9=%!uODi3r2G!#56$!u/Di3s3G!#9=%s!sSEt2G!#7f$t!ubEu2G!{C%ui3v2G!u`%v!u`Ew3G!#9u%w!sS'!}#=x3G!#4Z%x!u4Ey3G!#9u%y!sSEz3G!#9u%z!tUE{3G!#9u%{!sSE|3G!#9u%|!tUE}3G!#9u%}!sSE~3G!#9u%~!sSD402G!yg$40!x:D416Mmap_WpB2141i42!s6%P!s6$2i43!s6%S!s6$3i44!s6%Z!s6$4i45!s6%f!s6$5i465Moutc!s5$6i473Mfr!s3$7i483Mzs!s3$8i494Mout!s4$9i4:4Minp!s4$:i4;4Mwin!s4$;i4<6Mcode!s`%<i4=5Mwork!s5$=i4>5Mle!#F+$4>i4?3M!#Ev$4?i4@4Mrod!s4$@i4A3CSb!s3$Ai4B5Csp47!s5$Bi4C3CP!u{%Ci4D3CI!s3%Di4E3CI!v,%Ei4F3CS!s@%Fi4G3CS!s@%Gi4H3CSI!s3$Hi4I3CZ!sM%Ii4J3CZO!s3$Ji4K3CZ!sM%Ki4L3CZ!vx%Li4M3Cf!sZ%Mi4N3Cf!t%%Ni4O3Cf!sZ%Oi4P3Cf!sZ%!%0A$bi4Q3Co!s`%Qi4R3Co!s`%Ri4S3Co!s`%Si4T3Co!s`%Ti4U3Co!x3%Ui4V7Cnofas!wU%Vi4W6Chook!vs%!t%$2j!s+$!w<$2l!s+$!w+$2!%OS$e!s+$!4@K$oi4X4Cre!st%Xi4Y5Hdofs!zQ$Yi4Z5HextD!s5$Zi4[2T!s2%[!#3HC4\4!s`+\!sT7!#Lc$!sT%!stE]5Hl!tf']!sUE^!u-$L!sU$^i4_2T!s2%_!saE`4!s`+`!u-ea2CI!sr$a!~jEb3Hwb!sS$b!sSEc3Hw!v,%c!sSEd3Hwl!sS$d!sSC!s+$m!sLH!#?5Ci4e5Hsane!tI$e!sU=i4f3HB8!sM$fi4g5Hl25!s5%gi4h3Hh6!s3$hi4i2HV!s2$ii4j2HF!s2$ji4k2HM!s2$ki4l2R!w;%li4m2H!zC%mi4n1!sI%!#AD$=!ts$Bi4o1c!s=$oi4p1!vr%po").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma lf_call : forall s c r M R3,
    pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) -> is_mode s = LEN -> 6 <= ir_have r -> 258 <= ir_left r ->
    ir_bits r < 8 ->
    len_facts v s c -> LMEM v (mkW s c r) M -> RETC v (mkW s c r) M ->
    getr R3 1 = zw (addr! (AddrP.f_inflate + 0x1494)) -> getr R3 2 = zw (cv_sp v - 224) -> getr R3 10 = zw (cv_ZP v) -> getr R3 11 = zw (ir_out r) ->
    let w1 := inflate_fast (RESTORE (mkW s c r)) in
    exists R4 M4,
      msteps DPImg.psegs (mkst R3 (Z_to_bv 64 AddrP.f_inflate_fast) (lf_tower v s r M) s6p_rom) (mkst R4 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1494))) M4 s6p_rom)
      /\ getr R4 2 = zw (cv_sp v - 224)
      /\ (forall k : reg, In k if_kept -> getr R4 k = getr R3 k)
      /\ LMEM v (LOAD w1) M4 /\ RETC v (LOAD w1) M4
      /\ MFRAME v (ir_put r) (ir_put (w_r (LOAD w1))) M M4
      /\ w_r w1 = r /\ (is_mode (w_s w1) = LEN \/ is_mode (w_s w1) = TYPE \/ is_mode (w_s w1) = BAD)
      /\ 0 <= is_bits (w_s w1) < 8 /\ 0 <= is_hold (w_s w1) < 2 ^ is_bits (w_s w1)
      /\ pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (LOAD w1)
      /\ (same_blocks s (w_s w1) /\ is_wrap (w_s w1) = is_wrap s /\ is_wbits (w_s w1) = is_wbits s /\ is_flags (w_s w1) = is_flags s
          /\ is_havedict (w_s w1) = is_havedict s /\ (ic_msg (w_c w1) = ic_msg c \/ lf_msg_ok (Some (ic_msg (w_c w1))))).
  Proof.
    intros s c r M R3 HP Hmode Hh6 Hl258 HB8 HD HM HRC A1 A2 A10 A11.
    open_ictx C. pose proof HP as HP0. open_pinv HP0. open_rinv RI. open_cinv CI.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (HNO : 0 < cv_NO v) by (clear - Rpt0 Rpl Hl258; lia).
    assert (HNI : 0 < cv_NI v) by (clear - Rnx0 Rnh Hh6; lia).
    pose proof (LMEM_restore v C s c r M (ir_hold r) (ir_bits r) HM Hput) as HM1. change (wbytes _ _ _) with (lf_tower v s r M) in HM1.
    set (sR := iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) in *.
    set (cR := icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r)) (ir_left r)) (ir_next r)) (ir_have r)) in *.
    destruct (icset_cursors_facts c (ir_next r) (ir_have r) (ir_put r) (ir_left r)) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
    fold cR in K1, K2, K3, K4, K5, K6, K7, K8, K9, K10, K11.
    set (M1 := lf_tower v s r M) in *.
    open_lmem HM1. open_frame Mfr. open_zs Mzs. unfold mapped in Mmap_P, Mmap_S, Mmap_Z, Mmap_f.
    rewrite K1, K2, K3, K4 in *. 
    set (ob := mem_ob M1 (cv_P0 v) (cv_NO v)).
    set (cM := icset_outbuf cR ob).
    pose proof (icset_outbuf_facts cR ob) as Fo. fold cM in Fo.
    destruct Fo as (Fo1 & Fo2 & Fo3 & Fo4 & Fo5 & Fo6 & Fo7 & Fo8 & Fo9 & Fo10 & Fo11).
    rewrite ?K1 in Fo1. rewrite ?K2 in Fo2. rewrite ?K3 in Fo3. rewrite ?K4 in Fo4. rewrite K5 in Fo5. rewrite K7 in Fo11. rewrite K8 in Fo7. rewrite K9 in Fo8. rewrite K10 in Fo9. rewrite K11 in Fo10.
    assert (Hobl : arr_len ob = cv_NO v) by (subst ob; apply mem_ob_len).
    assert (Hobb : forall i, 0 <= i < arr_len ob -> 0 <= arr_get ob i < 256) by (intros i Hi; subst ob; rewrite mem_ob_get; apply mbyte_range).
    assert (Hobc : cells DPImg.psegs M1 (cv_P0 v) 1 1 (arr_len ob) (arr_get ob)).
    { rewrite Hobl. subst ob. apply mem_ob_cells; [exact Mmap_P | clear - CP0; lia | clear - CP0; lia]. }
    assert (Hagree : forall i, 0 <= i < ir_put r -> arr_get ob i = arr_get (ic_outbuf c) i).
    { intros i Hi. subst ob. rewrite <- K6.
      apply (mem_ob_prefix M1 (cv_P0 v) (cv_NO v) (ir_put r) (arr_get (ic_outbuf cR)) Mout); [| exact Mmap_P | clear - Hput; lia | clear - CP0; lia | clear - CP0; lia | exact Hi].
      intros j Hj. rewrite K6. apply Coutb. clear - Hj Hput; lia. }
    (* [comment removed for export] *)
    destruct HD as (Hsane & Hwh & Hwn & Hwl & Hws & Hwb & CIc & (extL & TL & HextL) & Hlofs & (extD & TD & HextD) & Hdofs).
    pose proof SR as X; unfold SRNGq in X.
    destruct X as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Sws & Swh & Swn & _ & _ & _ & _ & _ & Slc & Sdc & Slb & Sdb & _ & _ & _ & _ & _ & (_ & _ & Scodes) & Ssane & _).
    destruct (tab_ok_root _ _ _ _ TL) as (RtL & _ & _). destruct (tab_ok_root _ _ _ _ TD) as (RtD & _ & _).
    assert (EsR : is_codes sR = is_codes s /\ is_window sR = is_window s /\ is_hold sR = ir_hold r /\ is_bits sR = ir_bits r
                  /\ is_wsize sR = is_wsize s /\ is_whave sR = is_whave s /\ is_wnext sR = is_wnext s
                  /\ is_lenbits sR = is_lenbits s /\ is_distbits sR = is_distbits s /\ is_sane sR = is_sane s
                  /\ is_lencode sR = is_lencode s /\ is_distcode sR = is_distcode s /\ is_mode sR = is_mode s)
      by (subst sR; destruct s; repeat split; reflexivity).
    destruct EsR as (Ecd & Ewin & Ehd & Ebi & Ews & Ewh & Ewn & Elb & Edb & Esa & Elc & Edc & Emd).
    unfold sep in CfZ, CfS, CfI, CfP, CfW, CZS, CZI, CZO, CZW, CSI, CSP, CSW, CIP, CIW, CPW.
    unfold offimg, IMG6P_TOP in CoZ, CoS, CoI, CoP, CoW.
    pose proof if6p_RO as HRO.
    assert (CS8 : cv_S v mod 8 = 0).
    { clear - CS. destruct CS as (_ & _ & H16). apply Z.mod_divide in H16; [|lia]. destruct H16 as [k Hk]. rewrite Hk.
      replace (k * 16) with ((k * 2) * 8) by lia. apply Z.mod_mul. lia. }
    assert (PRE : iff_pre DPImg.psegs is6_LENFIX is6_DISTFIX ROD6P_LO ROD6P_HI IMG6P_TOP M1 (cv_sp v - 336) (zw (addr! (AddrP.f_inflate + 0x1494))) (iset_head sR (cv_hd v)) cM r
                    (cv_ZP v) (cv_S v) (cv_I0 v) (cv_P0 v) (cv_WB v)).
    { constructor.
      all: cbn [iset_head is_codes is_window is_hold is_bits is_wsize is_whave is_wnext is_lenbits is_distbits is_sane
                is_lencode is_distcode is_mode].
      all: rewrite ?Fo1, ?Fo2, ?Fo3, ?Fo4, ?Fo5, ?Fo6, ?Hobl, ?Cil, ?Ecd, ?Ewin, ?Ehd, ?Ebi, ?Ews, ?Ewh, ?Ewn, ?Elb, ?Edb, ?Esa, ?Elc, ?Edc, ?Hwl.
      all: try exact Hobc.
      all: try assumption.
      all: try (unfold sep).
      all: try (apply ret_ok_lit; [clear; lia | reflexivity]).
      all: try lazymatch goal with |- cell _ _ (cv_ZP v + 0) _ _ => exact Z0 end.
      all: try lazymatch goal with |- isl_scalars _ _ _ _ _ _ _ => rewrite <- is6_scalars_isl; exact Msc end.
      all: try lazymatch goal with |- cells _ _ (cv_WB v) 1 1 _ _ => destruct (Z.eq_dec (cv_WN v) 0) as [E0|E0]; [rewrite E0; intros i Hi; exfalso; clear - Hi; lia | exact (Mwin E0)] end.
      all: try exact Mrod.
      all: try lazymatch goal with |- mapped _ _ _ => intros x Hx; first [apply Mmap_f | apply Mmap_P | apply Mmap_Z | apply Mmap_S]; clear - Hx Csp; lia end.
      all: try lazymatch goal with |- match ?p with _ => _ end => first [exact Slc | exact Sdc] end.
      all: try (unfold ROD6P_LO, ROD6P_HI, IMG6P_TOP, is6_LENFIX, is6_DISTFIX in *;
                first [ clear - Csp; lia | clear - CZP; lia | clear - CS; lia | clear - CI0 Cil; lia | clear - CP0; lia | clear - CWB; lia
                      | clear - CoZ; lia | clear - CoS; lia | clear - CoP; lia
                      | clear - CfZ Csp; lia | clear - CfS Csp; lia | clear - CfI Csp HNI; lia | clear - CfP Csp HNO; lia | clear - CfW Csp; lia
                      | clear - CZO; lia | clear - CSP HNO; lia | clear - CIP; lia | clear - CPW HNO; lia | clear - CZS; lia | clear - CZI; lia
                      | clear - CZW; lia | clear - CSI HNI; lia | clear - CSW; lia
                      | clear - Rnx0 Rhv0 Rnh PNI; lia | clear - Rpt0 Rlf0 Rpl; lia | clear - Rout Routp Rpt0 Rlf0 Rpl; lia | clear - Rout PNO; lia | clear - PNO; lia
                      | clear - Rhold; lia | clear - Rbits; lia | clear - Hwh Hwn Hws CWB; lia | clear - RtL RtD; lia | clear - Hsane; lia
                      | clear - CZP CS8; lia | clear - CWB Hwl; lia | clear - CWB Hwl CI0; lia ]). }

    (* [comment removed for export] *)
    pose proof (FFOK _ _ _ _ s c r ob HP Hmode Hh6 Hl258 Hobl Hagree ltac:(rewrite <- Hobl; exact Hobb)) as Hok.
    change (ff_ok sR cM r = true) in Hok.
    assert (Hmsg : cell DPImg.psegs M1 (cv_ZP v + 48) 8 (msg6p_addr (ic_msg cM))) by (rewrite Fo11, <- K7; exact Z48).
    (* [comment removed for export] *)
    pose proof IFAST as IF. unfold inflate_fast_spec6p, inflate_fast_spec_at in IF.
    assert (Hok' : ff_ok (iset_head sR (cv_hd v)) cM r = true) by (rewrite InflFfHead.ff_ok_head; exact Hok).
    destruct (IF M1 (cv_sp v - 336) (zw (addr! (AddrP.f_inflate + 0x1494))) (iset_head sR (cv_hd v)) cM r (cv_ZP v) (cv_S v) (cv_I0 v) (cv_P0 v) (cv_WB v) R3 PRE Hmsg
                ltac:(clear - Rout Rlf0 PNO; lia) A1 ltac:(replace (cv_sp v - 336 + 112) with (cv_sp v - 224) by (clear; lia); exact A2) A10 A11 Hok')
      as (R4 & m' & Hms & B2 & Bkept & POST). clear IF.
    unfold FPOST in POST. cbv zeta in POST.
    change (inflate_fast (mkW (iset_head sR (cv_hd v)) cM r)) with (inflate_fast (InflatePHead.whd (mkW sR cM r) (cv_hd v))) in POST.
    rewrite InflatePHead.hob_inflate_fast in POST. unfold InflatePHead.whd in POST. cbn [w_s w_c w_r] in POST.
    destruct POST as (Pr & Pin & (Pti & Pto & Pad & Pdt) & Plen & Pb & Pcells & Pz0 & Pz8 & Pz24 & Pz32 & Psc & Pmsg & Pag & Pgrow & Pnin & Pnout & Phold & Pbits).
    cbn [iset_head is_hold is_bits] in Phold, Pbits.
    rewrite Fo6, Hobl in Plen, Pb, Pcells, Pnout, Pag. rewrite Fo5 in Pin, Pnin. rewrite Cil in Pnin.
    (* [comment removed for export] *)
    destruct (FASTOK _ _ _ _ s c r HP Hmode Hh6 Hl258 HB8) as (HG & HPI1 & Hb8).
    change (RESTORE (mkW s c r)) with (mkW sR cR r) in HPI1, Hb8 |- *.
    assert (HG' : ffG (mkW sR cM r) = true).
    { unfold cM. rewrite (GFAST_OB sR cR ob r ltac:(rewrite Hobl, K6, Col; reflexivity) ltac:(rewrite K3, K6; exact Hagree)). exact HG. }
    assert (Hceq : ceq cR cM).
    { unfold ceq, agree_below. rewrite Fo6, K3, K6, Hobl, Col. split; [reflexivity|]. split; [reflexivity|]. exact Hagree. }
    destruct (inflate_fast_rel sR cR cM r Hceq HG') as (Es & Er & Hceq' & Elen).
    (* [comment removed for export] *)
    destruct (lf_shape_msg sR cR r) as (fh & fb & om & ob1 & fi & fo & ai & ao & omsg & Hom & Homsg & Es1 & Er1 & Ec1).
    remember (inflate_fast (mkW sR cM r)) as w2 eqn:Ew2 in *.
    remember (inflate_fast (mkW sR cR r)) as w1 eqn:Ew1 in *.
    destruct w1 as [s1 c1 r1]. destruct w2 as [s2 c2 r2]. cbn [w_s w_c w_r] in *. subst r2 s2 r1.
    destruct Hceq' as [Ec2 [Elen2 Hag2]].
    pose proof (icset_outbuf_facts c1 (ic_outbuf c2)) as G. rewrite <- Ec2 in G.
    destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11).
    rewrite G1 in Pz0, Pnin. rewrite G2 in Pz8. rewrite G3 in Pz24, Pnout. rewrite G4 in Pz32. rewrite G5 in Pin.
    rewrite G7 in Pti. rewrite G8 in Pto. rewrite G9 in Pad. rewrite G10 in Pdt. rewrite G11 in Pmsg.
    rewrite Fo7 in Pti. rewrite Fo8 in Pto. rewrite Fo9 in Pad. rewrite Fo10 in Pdt.
    assert (Eflds : is_lens s1 = is_lens s /\ is_work s1 = is_work s /\ is_codes s1 = is_codes s /\ is_window s1 = is_window s
                    /\ is_self_blk s1 = is_self_blk s /\ is_window_blk s1 = is_window_blk s /\ is_wbits s1 = is_wbits s
                    /\ is_hold s1 = fh /\ is_bits s1 = fb
                    /\ (is_mode s1 = LEN \/ is_mode s1 = TYPE \/ is_mode s1 = BAD)
                    /\ (is_wrap s1 = is_wrap s /\ is_flags s1 = is_flags s /\ is_havedict s1 = is_havedict s)).
    { rewrite Es1. clear - Hom Hmode. subst sR. destruct om as [md|].
      - assert (Hmd : md = TYPE \/ md = BAD) by (destruct Hom as [X|[X|X]]; [discriminate X | injection X as <-; left; reflexivity | injection X as <-; right; reflexivity]).
        destruct s; cbn; repeat split; try reflexivity. right; exact Hmd.
      - destruct s; cbn in Hmode |- *; repeat split; try reflexivity. left; exact Hmode. }
    destruct Eflds as (El1 & Ewk1 & Ecd1 & Ewin1 & Esb1 & Ewb1 & Ewbits1 & Efh & Efb & Hmd1 & (Ewr1 & Efl1 & Ehd1)).
    assert (Hmsg1 : ic_msg c1 = ic_msg c \/ lf_msg_ok (Some (ic_msg c1))).
    { rewrite Ec1. rewrite <- K7. clear - Homsg. destruct omsg as [mg|]; [right; match goal with |- lf_msg_ok (Some ?x) => replace x with mg by (destruct cR; reflexivity) end; exact Homsg | left; destruct cR; reflexivity]. }
    rewrite Efb in Pbits, Phold. rewrite Efh in Phold.
    assert (TA : forall a (w : nat) x, cell DPImg.psegs M1 a w x -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
              (a + Z.of_nat w <= cv_sp v - 336 \/ cv_sp v - 224 <= a) ->
              (a + Z.of_nat w <= cv_P0 v \/ cv_P0 v + cv_NO v <= a) ->
              (a + Z.of_nat w <= cv_ZP v \/ cv_ZP v + 12 <= a) -> (a + Z.of_nat w <= cv_ZP v + 24 \/ cv_ZP v + 36 <= a) -> (a + Z.of_nat w <= cv_ZP v + 48 \/ cv_ZP v + 56 <= a) ->
              (a + Z.of_nat w <= cv_S v + 8 \/ cv_S v + 12 <= a) -> (a + Z.of_nat w <= cv_S v + 96 \/ cv_S v + 108 <= a) ->
              cell DPImg.psegs m' a w x).
    { clear - Pag. intros a w x Hc Ha Hw D1 D2 D3 D4 D5 D6 D7. apply (cell_agree_out DPImg.psegs _ M1 m' a w x Pag); [| exact Ha | exact Hw | exact Hc].
      intros y Hy. unfold FFall. cbn [in_franges]. lia. }
    assert (TAs : forall P st (w : nat) n f, cells DPImg.psegs M1 P st w n f -> Z.of_nat w <= st -> 0 <= P -> P + st * n <= 2 ^ 64 ->
              (P + st * n <= cv_sp v - 336 \/ cv_sp v - 224 <= P) ->
              (P + st * n <= cv_P0 v \/ cv_P0 v + cv_NO v <= P) ->
              (P + st * n <= cv_ZP v \/ cv_ZP v + 56 <= P) ->
              (P + st * n <= cv_S v + 8 \/ cv_S v + 108 <= P) ->
              cells DPImg.psegs m' P st w n f).
    { clear - Pag. intros P st w n f Hc Hwst HP HPn D1 D2 D3 D4. apply (cells_agree_out DPImg.psegs _ M1 m' P st w n f Pag); [| exact Hwst | exact HP | exact HPn | exact Hc].
      intros y Hy. unfold FFall. cbn [in_franges]. lia. }

    assert (EsR2 : is_lens sR = is_lens s /\ is_work sR = is_work s) by (subst sR; clear; destruct s; split; reflexivity).
    destruct EsR2 as [EsRl EsRw].
    pose proof (FFRAME sR cM r) as FR. cbv zeta in FR. rewrite <- Ew2 in FR. cbn [w_c] in FR. rewrite Fo3, Fo6 in FR.
    destruct FR as (FRle & FRlen & FRget). rewrite G3 in FRle, FRget.
    exists R4, m'.
    split; [unfold A6P_INFLATE_FAST in Hms; exact Hms|].
    split; [replace (cv_sp v - 224) with (cv_sp v - 336 + 112) by (clear; lia); exact B2|].
    split; [exact Bkept|].
    split.
    { unfold LOAD, wset_r. cbn [w_s w_c w_r]. constructor; cbn [w_s w_c w_r ir_put ir_out ir_ret].
      - intros x Hx. rewrite (Pag x); [exact (Mrod x Hx)|]. unfold FFall. cbn [in_franges]. unfold ROD6P_LO, ROD6P_HI in Hx.
        specialize (CoP HNO). clear - Hx Csp CoP CoZ CoS. lia.
      - rewrite is6_scalars_isl. unfold is6_LENFIX, is6_DISTFIX in Psc. exact Psc.
      - rewrite El1, <- EsRl. apply (TAs _ _ _ _ _ Mlens); [cbn; clear; lia | clear - CS; lia | clear - CS; lia | clear - CfS; lia | specialize (CSP HNO); clear - CSP; lia | clear - CZS; lia | clear; lia].
      - rewrite Ewk1, <- EsRw. apply (TAs _ _ _ _ _ Mwork); [cbn; clear; lia | clear - CS; lia | clear - CS; lia | clear - CfS; lia | specialize (CSP HNO); clear - CSP; lia | clear - CZS; lia | clear; lia].
      - rewrite Ecd1, <- Ecd. apply (TAs _ _ _ _ _ Mcodes); [cbn; clear; lia | clear - CS; lia | clear - CS; lia | clear - CfS; lia | specialize (CSP HNO); clear - CSP; lia | clear - CZS; lia | clear; lia].
      - intros HWN. rewrite Ewin1, <- Ewin. apply (TAs _ _ _ _ _ (Mwin HWN)); [cbn; clear; lia | clear - CWB; lia | clear - CWB; lia | clear - CfW HWN CWB; lia | specialize (CPW HNO); clear - CPW HWN CWB; lia | clear - CZW HWN CWB; lia | clear - CSW HWN CWB; lia].
      - rewrite Pin, <- K5. apply (TAs _ _ _ _ _ Minp); [cbn; clear; lia | clear - CI0; lia | clear - CI0; lia | specialize (CfI HNI); clear - CfI; lia | clear - CIP HNI; lia | clear - CZI HNI; lia | specialize (CSI HNI); clear - CSI; lia].
      - intros i Hi. rewrite <- (Hag2 i Hi). apply Pcells. clear - Hi Pnout. lia.
      - unfold izs6p. rewrite Pti, Pto, Pad, Pdt, <- K8, <- K9, <- K10, <- K11.
        split; [exact Pz0|]. split; [exact Pz8|].
        split; [apply (TA _ _ _ Z16); specialize (CfZ); clear - CZP CfZ CZO CZS HNO; cbn; lia|].
        split; [exact Pz24|]. split; [exact Pz32|].
        split; [apply (TA _ _ _ Z40); clear - CZP CfZ CZO CZS HNO; cbn; lia|].
        split; [exact Pmsg|].
        split; [apply (TA _ _ _ Z56); clear - CZP CfZ CZO CZS HNO; cbn; lia|].
        split; [apply (TA _ _ _ Z64); clear - CZP CfZ CZO CZS HNO; cbn; lia|].
        split; [apply (TA _ _ _ Z72); clear - CZP CfZ CZO CZS HNO; cbn; lia|].
        split; [apply (TA _ _ _ Z80); clear - CZP CfZ CZO CZS HNO; cbn; lia|].
        split; [apply (TA _ _ _ Z96); clear - CZP CfZ CZO CZS HNO; cbn; lia|].
        apply (TA _ _ _ Z88); clear - CZP CfZ CZO CZS HNO; cbn; lia.   (* P2-A (J6U's data_type cell) *)
      - unfold iframe6p. unfold INF_FRAME.
        split.
        { intros rg o Hro. pose proof (Fsv rg o Hro) as X. cbn in Hro.
          assert (Ho : 120 <= o /\ o + 8 <= 224)
            by (clear -Hro; destruct Hro as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]]]]]; injection E as <- <-; lia). clear Hro.
          apply (TA _ _ _ X); specialize (CfP HNO); clear - Csp CfP CfZ CfS Ho; cbn; lia. }
        rewrite ?Z.add_0_r.
        repeat match goal with |- _ /\ _ => split end;
          (eapply TA; [eassumption | | | | | | | | |]; specialize (CfP HNO); clear - Csp CfP CfZ CfS; cbn; lia).
      - apply (TA _ _ _ Moutc); specialize (CfP HNO); clear - Csp CfP CfZ CfS; cbn; lia.
      - intros x Hx. apply Pgrow. apply Mmap_f. exact Hx.
      - intros x Hx. apply Pgrow. apply Mmap_Z. exact Hx.
      - intros x Hx. apply Pgrow. apply Mmap_S. exact Hx.
      - intros x Hx. apply Pgrow. apply Mmap_P. exact Hx.
      - intros HWN x Hx. apply Pgrow. apply (Mmap_W HWN). exact Hx. }
    assert (HF1 : MFRAME v (ir_put r) (ir_put r) M M1).
    { unfold M1, lf_tower.
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| clear; lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| clear; lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| clear; lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| clear; lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| clear; lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| clear; lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
      apply MFRAME_refl. }
    split.
    { (* [comment removed for export] *) assert (HRC1 : RETC v (mkW sR cR r) M1).
      { unfold M1, lf_tower. apply (RETC_regs v (mkW s c r)); [| reflexivity].
        do 6 (apply (RETC_other v C); [| clear - CS CZP; lia | rewrite length_Z_to_le_bytes; clear - CS CZP; cbn; lia
                                       | rewrite length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; clear - CfS CS CfZ CZP; lia]).
        exact HRC. }
      unfold RETC, LOAD, wset_r in HRC1 |- *. cbn [w_r ir_ret] in HRC1 |- *. unfold INF_FRAME in HRC1 |- *.
      apply (TA _ _ _ HRC1); specialize (CfP HNO); clear - Csp CfP CfZ CfS; cbn; lia. }
    split.
    { (* [comment removed for export] *) unfold LOAD, wset_r. cbn [w_r ir_put].
      destruct HF1 as (_ & Hg1 & HE1). unfold INF_FRAME, INF_SCRATCH in HE1. cbn [w_c].
      split; [exact FRle|]. split; [intros x Hx; apply Pgrow, Hg1, Hx|].
      unfold INF_FRAME, INF_SCRATCH. intros x N1 N2 N3 N4.
      destruct (Z_lt_le_dec (bv_unsigned x) (cv_P0 v)) as [Hlo|Hlo]; [| destruct (Z_lt_le_dec (bv_unsigned x) (cv_P0 v + cv_NO v)) as [Hin|Hhi]].
      - rewrite (Pag x); [apply HE1; [assumption | assumption | assumption | clear; lia]|]. unfold FFall. cbn [in_franges]. clear - Hlo N1 N2 N3. lia.
      - set (i := bv_unsigned x - cv_P0 v).
        assert (Hi : 0 <= i < cv_NO v /\ (i < ir_put r \/ ic_next_out c1 <= i)) by (subst i; clear - Hlo Hin N4; lia).
        rewrite <- (HE1 x N1 N2 N3 ltac:(clear; lia)).
        assert (Ex : x = zw (cv_P0 v + 1 * i)) by (subst i; symmetry; rewrite Z.mul_1_l, Zplus_minus; apply zw_u).
        rewrite Ex. apply (cell1_same M1 m' (cv_P0 v + 1 * i) (arr_get ob i)).
        + exact (Hobc i ltac:(rewrite Hobl; exact (proj1 Hi))).
        + rewrite <- (FRget i (proj2 Hi)). exact (Pcells i (proj1 Hi)).
        + apply Mmap_P. rewrite u_zw_small by (clear - Hi CP0; lia). clear - Hi; lia.
        + apply Pgrow, Mmap_P. rewrite u_zw_small by (clear - Hi CP0; lia). clear - Hi; lia.
      - rewrite (Pag x); [apply HE1; [assumption | assumption | assumption | clear; lia]|]. unfold FFall. cbn [in_franges]. clear - Hhi N1 N2 N3. lia. }
    split; [reflexivity|]. split; [exact Hmd1|]. rewrite Efb, Efh. split; [exact Pbits|]. split; [exact Phold|].
    split; [exact HPI1|].
    unfold same_blocks. rewrite Esb1, Ewb1, Ewbits1, Ewr1, Efl1, Ehd1.
    split; [repeat split; reflexivity|]. do 4 (split; [reflexivity|]). exact Hmsg1.
  Qed.
  (* [comment removed for export] *)
  Definition ret_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (22, EAdd (EVar 33%nat) (ELit 168)); (25, ELit AddrP.a_inflate_1); (20, ELit 16209)].
  Definition ilR : cfg := CFG [] [] arm_rets (pc6p_disp :: arm_stops) [].

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma lf_ret : forall s1 c1 (r : iregs) R4 M4,
    let w1 := LOAD (mkW s1 c1 r) in
    LMEM v w1 M4 -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) w1 ->
    (is_mode s1 = LEN \/ is_mode s1 = TYPE \/ is_mode s1 = BAD) -> 0 <= is_bits s1 < 8 ->
    getr R4 2 = zw (cv_sp v - 224) -> getr R4 8 = zw (cv_S v) -> getr R4 22 = zw (cv_S v + 168) -> getr R4 25 = zw A6P_JTAB ->
    getr R4 20 = zw 16209 -> getr R4 3 = getr (cv_R0 v) 3 -> getr R4 4 = getr (cv_R0 v) 4 ->
    let w' := if is_mode s1 =? TYPE then mkW (iset_back s1 (-1)) c1 (w_r w1) else w1 in
    let M' := if is_mode s1 =? TYPE then wbytes M4 (zw (cv_S v + 7164)) (Z_to_le_bytes 4 (-1)) else M4 in
    exists R',
      msteps DPImg.psegs (mkst R4 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1494))) M4 s6p_rom) (mkst R' (Z_to_bv 64 (arm6p_pc (is_mode s1))) M' s6p_rom)
      /\ LFIX v R' /\ LVARS v w' R' /\ getr R' 9 = zw (-3)
      /\ LMEM v w' M'.
  Proof.
    intros s1 c1 r R4 M4. cbv zeta. intros HM HP Hmd Hb8 A2 A25 A21 A24 A19 A3 A4.
    open_ictx C. pose proof HP as HP0. open_pinv HP0. open_rinv RI. open_cinv CI.
    unfold LOAD, wset_r in *. cbn [w_s w_c w_r ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in *.
    open_lmem HM. open_frame Mfr. open_zs Mzs. unfold mapped in *.
    pose proof (is6p_mode_h _ _ _ _ Msc) as C8. pose proof (is6p_hold_h _ _ _ _ Msc) as C80. pose proof (is6p_bits_h _ _ _ _ Msc) as C88.
    assert (Hput : 0 <= ic_next_out c1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    set (r' := mkIR (ic_next_in c1) (ic_avail_in c1) (ic_next_out c1) (ic_avail_out c1) (is_hold s1) (is_bits s1) (ir_in r) (ir_out r) (ir_ret r)) in *.
    change (ic_next_in c1) with (ir_next r') in Z0. rewrite Z.add_0_r in Z0. change (ic_avail_in c1) with (ir_have r') in Z8.
    change (ic_next_out c1) with (ir_put r') in Z24. change (ic_avail_out c1) with (ir_left r') in Z32.
    change (is_hold s1) with (ir_hold r') in C80. change (is_bits s1) with (ir_bits r') in C88.
    assert (B36 : 0 <= ir_have r' < 2 ^ 31) by (subst r'; cbn; clear - Rhv0 Rnh Rnx0 CI0; lia).
    assert (B38 : 0 <= ir_put r' < 2 ^ 31) by (subst r'; cbn; clear - Rpt0 Rpl Rlf0 CP0; lia).
    assert (B39 : 0 <= ir_left r' < 2 ^ 31) by (subst r'; cbn; clear - Rpt0 Rpl Rlf0 CP0; lia).
    assert (B40 : 0 <= ir_hold r' < 2 ^ 64) by (subst r'; cbn; clear - Rhold64; exact Rhold64).
    assert (B41 : 0 <= ir_bits r' < 64) by (subst r'; cbn; clear - Hb8; lia).
    assert (B42 : 0 <= ir_out r' < 2 ^ 31) by (subst r'; cbn; clear - Rout Rlf0 CP0; lia).
    assert (B44 : 0 <= ir_next r' < 2 ^ 31) by (subst r'; cbn; clear - Rnx0 Rnh Rhv0 CI0; lia).
    destruct Hmd as [Hm|[Hm|Hm]]; rewrite Hm in C8 |- *.
    2:{ (* [comment removed for export] *)
      change (TYPE =? TYPE) with true. cbv iota. change (arm6p_pc TYPE) with (addr! (AddrP.f_inflate + 0x4d0)).
      hide_disj_inflalenfp. l1sx_armP (@nil (Z * expr)) ilR 24%nat [false]
        [RVal (EVar 34%nat); RVal (EAdd (EVar 43%nat) (EVar 44%nat)); RVal (EVar 36%nat); RVal (EAdd (EVar 37%nat) (EVar 38%nat)); RVal (EVar 39%nat);
         RVal (ELit 16191); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EAdd (EVar 33%nat) (ELit 7160)); RVal (EVar 35%nat); RVal (ELit 18446744073709535436)]
        ret_pins (@nil (nat * Z)) v r' (@nil Z) NoVals F0
        (mkst R4 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1494))) M4 s6p_rom) R5 HR5 Hfr5 Hms5.
      5: l1sx_ob_sok.
      4: l1sx_ob_fb.
      3: l1sx_cut_vb.
      3-28: l1sx_go.
      2: l1sx_ob_pins.
      1: l1sx_cut_sc.
      4-13: l1sx_go.
      1-3: l1sx_go.
      all: unhide_disj_inflalenfp.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFTR1" G end.
      set (M5 := wbytes M4 (zw (cv_S v + 7164)) (Z_to_le_bytes 4 (-1))) in *.
      assert (HM5 : LMEM v (mkW (iset_back s1 (-1)) c1 r') M5).
      { apply (LMEM_store_scalar v C s1 c1 r' _ M4 7164 _ HM); [clear; lia | cbn; clear; lia | exact Hput | | | | | ]; try (destruct s1; reflexivity).
        apply (is6p_upd_back_h M4 (cv_S v) _ s1 (-1) Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      pose proof (lm_rod _ _ _ HM5) as Mrod5.
      symex_reg HR5 (10%bv : reg) as Q10. symex_reg HR5 (11%bv : reg) as Q11. symex_reg HR5 (26%bv : reg) as Q27.
      symex_reg HR5 (18%bv : reg) as Q9. symex_reg HR5 (19%bv : reg) as Q18. symex_reg HR5 (1%bv : reg) as Q1.
      symex_reg HR5 (23%bv : reg) as Q22. symex_reg HR5 (24%bv : reg) as Q23. symex_reg HR5 (31%bv : reg) as Q31. symex_reg HR5 (29%bv : reg) as Q29.
      change 18446744073709535436 with ((-16180) mod 2 ^ 64) in Q31. rewrite zw_neg_mod in Q31.
      assert (Q2 : getr R5 2 = zw (cv_sp v - 224)) by (rewrite (Hfr5 (2%bv : reg) eq_refl); exact A2).
      assert (Q25 : getr R5 8 = zw (cv_S v)) by (rewrite (Hfr5 (8%bv : reg) eq_refl); exact A25).
      assert (Q21 : getr R5 22 = zw (cv_S v + 168)) by (rewrite (Hfr5 (22%bv : reg) eq_refl); exact A21).
      assert (Q24 : getr R5 25 = zw AddrP.a_inflate_1) by (rewrite (Hfr5 (25%bv : reg) eq_refl); unfold A6P_JTAB in A24; exact A24).
      assert (Q19 : getr R5 20 = zw 16209) by (rewrite (Hfr5 (20%bv : reg) eq_refl); exact A19).
      assert (Q3 : getr R5 3 = getr (cv_R0 v) 3) by (rewrite (Hfr5 (3%bv : reg) eq_refl); exact A3).
      assert (Q4 : getr R5 4 = getr (cv_R0 v) 4) by (rewrite (Hfr5 (4%bv : reg) eq_refl); exact A4).
      clear Hfr5 HR5.
      pose proof (is6p_mode_h _ _ _ _ (lm_sc _ _ _ HM5)) as C8'. cbn [w_s] in C8'.
      replace (is_mode (iset_back s1 (-1))) with TYPE in C8' by (rewrite <- Hm; destruct s1; reflexivity).
      hide_disj_inflalenfp. j11_symex ilS 12%nat [true] [RVal (ELit 16191); RVal (ELit (JT TYPE))] (@nil (Z * expr)) (@nil (nat * Z)) v r' (@nil Z) NoVals F0
        (mkst R5 (Z_to_bv 64 pc6p_disp) M5 s6p_rom) R' HR' Hfr Hms.
      all: unhide_disj_inflalenfp.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFTR2" G end.
      exists R'. split; [eapply msteps_trans; [by_run Hms5 | subst M5; by_run Hms]|].
      split; [unfold LFIX, INF_FRAME, A6P_JTAB; regs_via Hfr|].
      split; [unfold LVARS; cbn [w_r]; symex_reg HR' (27%bv : reg) as G26'; regs_via Hfr; exact G26'|].
      split; [symex_reg HR' (9%bv : reg) as G8'; exact G8'|].
      exact HM5. }
    - (* [comment removed for export] *)
      change (LEN =? TYPE) with false. cbv iota. change (arm6p_pc LEN) with (addr! (AddrP.f_inflate + 0x1458)).
      hide_disj_inflalenfp. arm_symexP (@nil (Z * expr)) ilR 24%nat [true]
        [RVal (EVar 34%nat); RVal (EAdd (EVar 43%nat) (EVar 44%nat)); RVal (EVar 36%nat); RVal (EAdd (EVar 37%nat) (EVar 38%nat)); RVal (EVar 39%nat);
         RVal (ELit 16200); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 35%nat); RVal (ELit 18446744073709535436)]
        ret_pins (@nil (nat * Z)) v r' (@nil Z) NoVals F0
        (mkst R4 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1494))) M4 s6p_rom) R5 HR5 Hfr5 Hms5.
      all: unhide_disj_inflalenfp.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFTR3" G end.
      symex_reg HR5 (10%bv : reg) as Q10. symex_reg HR5 (11%bv : reg) as Q11. symex_reg HR5 (26%bv : reg) as Q27.
      symex_reg HR5 (18%bv : reg) as Q9. symex_reg HR5 (19%bv : reg) as Q18. symex_reg HR5 (1%bv : reg) as Q1.
      symex_reg HR5 (23%bv : reg) as Q22. symex_reg HR5 (24%bv : reg) as Q23. symex_reg HR5 (31%bv : reg) as Q31. symex_reg HR5 (29%bv : reg) as Q29.
      change 18446744073709535436 with ((-16180) mod 2 ^ 64) in Q31. rewrite zw_neg_mod in Q31.
      assert (Q2 : getr R5 2 = zw (cv_sp v - 224)) by (rewrite (Hfr5 (2%bv : reg) eq_refl); exact A2).
      assert (Q25 : getr R5 8 = zw (cv_S v)) by (rewrite (Hfr5 (8%bv : reg) eq_refl); exact A25).
      assert (Q21 : getr R5 22 = zw (cv_S v + 168)) by (rewrite (Hfr5 (22%bv : reg) eq_refl); exact A21).
      assert (Q24 : getr R5 25 = zw AddrP.a_inflate_1) by (rewrite (Hfr5 (25%bv : reg) eq_refl); unfold A6P_JTAB in A24; exact A24).
      assert (Q19 : getr R5 20 = zw 16209) by (rewrite (Hfr5 (20%bv : reg) eq_refl); exact A19).
      assert (Q3 : getr R5 3 = getr (cv_R0 v) 3) by (rewrite (Hfr5 (3%bv : reg) eq_refl); exact A3).
      assert (Q4 : getr R5 4 = getr (cv_R0 v) 4) by (rewrite (Hfr5 (4%bv : reg) eq_refl); exact A4).
      clear Hfr5 HR5.
      hide_disj_inflalenfp. j11_symex ilS 12%nat [true] [RVal (ELit 16200); RVal (ELit (JT LEN))] (@nil (Z * expr)) (@nil (nat * Z)) v r' (@nil Z) NoVals F0
        (mkst R5 (Z_to_bv 64 pc6p_disp) M4 s6p_rom) R' HR' Hfr Hms.
      all: unhide_disj_inflalenfp.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFTR4" G end.
      exists R'. split; [eapply msteps_trans; [by_run Hms5 | by_run Hms]|].
      split; [unfold LFIX, INF_FRAME, A6P_JTAB; regs_via Hfr|].
      split; [unfold LVARS; cbn [w_r]; symex_reg HR' (27%bv : reg) as G26'; regs_via Hfr; exact G26'|].
      split; [symex_reg HR' (9%bv : reg) as G8'; exact G8'|].
      exact HM.
    - (* [comment removed for export] *)
      change (BAD =? TYPE) with false. cbv iota. change (arm6p_pc BAD) with (addr! (AddrP.f_inflate + 0x1b70)).
      hide_disj_inflalenfp. arm_symexP (@nil (Z * expr)) ilR 24%nat [true]
        [RVal (EVar 34%nat); RVal (EAdd (EVar 43%nat) (EVar 44%nat)); RVal (EVar 36%nat); RVal (EAdd (EVar 37%nat) (EVar 38%nat)); RVal (EVar 39%nat);
         RVal (ELit 16209); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 35%nat); RVal (ELit 18446744073709535436)]
        ret_pins (@nil (nat * Z)) v r' (@nil Z) NoVals F0
        (mkst R4 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1494))) M4 s6p_rom) R5 HR5 Hfr5 Hms5.
      all: unhide_disj_inflalenfp.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFTR5" G end.
      symex_reg HR5 (10%bv : reg) as Q10. symex_reg HR5 (11%bv : reg) as Q11. symex_reg HR5 (26%bv : reg) as Q27.
      symex_reg HR5 (18%bv : reg) as Q9. symex_reg HR5 (19%bv : reg) as Q18. symex_reg HR5 (1%bv : reg) as Q1.
      symex_reg HR5 (23%bv : reg) as Q22. symex_reg HR5 (24%bv : reg) as Q23. symex_reg HR5 (31%bv : reg) as Q31. symex_reg HR5 (29%bv : reg) as Q29.
      change 18446744073709535436 with ((-16180) mod 2 ^ 64) in Q31. rewrite zw_neg_mod in Q31.
      assert (Q2 : getr R5 2 = zw (cv_sp v - 224)) by (rewrite (Hfr5 (2%bv : reg) eq_refl); exact A2).
      assert (Q25 : getr R5 8 = zw (cv_S v)) by (rewrite (Hfr5 (8%bv : reg) eq_refl); exact A25).
      assert (Q21 : getr R5 22 = zw (cv_S v + 168)) by (rewrite (Hfr5 (22%bv : reg) eq_refl); exact A21).
      assert (Q24 : getr R5 25 = zw AddrP.a_inflate_1) by (rewrite (Hfr5 (25%bv : reg) eq_refl); unfold A6P_JTAB in A24; exact A24).
      assert (Q19 : getr R5 20 = zw 16209) by (rewrite (Hfr5 (20%bv : reg) eq_refl); exact A19).
      assert (Q3 : getr R5 3 = getr (cv_R0 v) 3) by (rewrite (Hfr5 (3%bv : reg) eq_refl); exact A3).
      assert (Q4 : getr R5 4 = getr (cv_R0 v) 4) by (rewrite (Hfr5 (4%bv : reg) eq_refl); exact A4).
      clear Hfr5 HR5.
      hide_disj_inflalenfp. j11_symex ilS 12%nat [true] [RVal (ELit 16209); RVal (ELit (JT BAD))] (@nil (Z * expr)) (@nil (nat * Z)) v r' (@nil Z) NoVals F0
        (mkst R5 (Z_to_bv 64 pc6p_disp) M4 s6p_rom) R' HR' Hfr Hms.
      all: unhide_disj_inflalenfp.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFTR6" G end.
      exists R'. split; [eapply msteps_trans; [by_run Hms5 | by_run Hms]|].
      split; [unfold LFIX, INF_FRAME, A6P_JTAB; regs_via Hfr|].
      split; [unfold LVARS; cbn [w_r]; symex_reg HR' (27%bv : reg) as G26'; regs_via Hfr; exact G26'|].
      split; [symex_reg HR' (9%bv : reg) as G8'; exact G8'|].
      exact HM.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* P2-A (J6U's LenF): bk_ok after inflate_fast, whose mode is LEN, TYPE or BAD *)
  Local Ltac bk3 s1 Hmd :=
    unfold bk_ok; clear - Hmd; destruct s1; cbn in Hmd |- *; split; intros EQ; exfalso;
    destruct Hmd as [E|[E|E]]; rewrite E in EQ; discriminate.

  Lemma lenF_core : forall s c r R M,
    pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) -> is_mode s = LEN -> len_facts v s c ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    6 <= ir_have r -> 258 <= ir_left r -> ir_bits r < 8 ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1458))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_LEN ivar_16 (mkW s c r)) R' M' pc'.
  Proof.
    intros s c r R M HP Hmode HD HM HRC HX HF HV Hh6 Hl258 HB8.
    rewrite (arm_LEN_fast s c r Hh6 Hl258 HB8). cbv zeta.
    pose proof HP as HP0. open_pinv HP0.
    open_ictx C. open_lx HX. pose proof HF as HF0. open_fix HF0.
    destruct (lf_pre s c r R M HD RI HM HF HV Hh6 Hl258 HB8) as (R1 & Hms1 & A10 & A11 & A1 & A2 & Hfr1).
    destruct (lf_call s c r M R1 HP Hmode Hh6 Hl258 HB8 HD HM HRC A1 A2 A10 A11)
      as (R4 & M4 & Hms2 & B2 & Bkept & HM4 & HRC4 & HF4 & Er & Hmd & Hb8 & Hhold & HP4 & (Hsb & Ewr & Ewb & Efl & Ehd & Hmsg)).
    remember (inflate_fast (RESTORE (mkW s c r))) as w1 eqn:Ew1. destruct w1 as [s1 c1 r1]. cbn [w_s w_c w_r] in *. subst r1.
    assert (KR : forall k : reg, In k if_kept -> reg_in k [1; 10; 11; 12]%bv = false -> getr R4 k = getr R k)
      by (intros k Hk Hk'; rewrite (Bkept k Hk); exact (Hfr1 k Hk')).
    (* [comment removed for export] *)
    destruct (lf_ret s1 c1 r R4 M4 HM4 HP4 Hmd Hb8 B2
                ltac:(rewrite (KR (8%bv : reg)); [exact G25 | cbn; clear; tauto | reflexivity])
                ltac:(rewrite (KR (22%bv : reg)); [exact G21 | cbn; clear; tauto | reflexivity])
                ltac:(rewrite (KR (25%bv : reg)); [unfold A6P_JTAB; exact G24 | cbn; clear; tauto | reflexivity])
                ltac:(rewrite (KR (20%bv : reg)); [exact G19 | cbn; clear; tauto | reflexivity])
                ltac:(rewrite (KR (3%bv : reg)); [exact G3 | cbn; clear; tauto | reflexivity])
                ltac:(rewrite (KR (4%bv : reg)); [exact G4 | cbn; clear; tauto | reflexivity]))
      as (R' & Hms3 & HF' & HV' & G8' & HM').
    unfold LOAD, wset_r in HV', HM', HRC4, HF4, HP4 |- *. cbn [w_s w_c w_r ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in HV', HM', HRC4, HF4, HP4 |- *.
    assert (Hmsg' : -1 <= ic_msg c1 <= 27).
    { destruct Hmsg as [E | [E|[E|[E|E]]]]; [rewrite E; exact Xmsg | discriminate E | injection E as E | injection E as E | injection E as E];
        rewrite E; cbv; split; discriminate. }
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (Hlive : live_mode (is_mode s1)) by (destruct Hmd as [E|[E|E]]; rewrite E; live_mode_tac).
    destruct Hsb as (S1 & S2 & S3).
    unfold RETC in HRC4 |- *. cbn [w_r ir_ret] in HRC4 |- *.
    destruct (is_mode s1 =? TYPE) eqn:ET.
    - (* [comment removed for export] *)
      exists R', (wbytes M4 (zw (cv_S v + 7164)) (Z_to_le_bytes 4 (-1))), (arm6p_pc (is_mode s1)).
      split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
      cbn [arm_post w_s w_r ir_put]. replace (is_mode (iset_back s1 (-1))) with (is_mode s1) by (destruct s1; reflexivity).
      split; [reflexivity|]. split; [| split].
      + split; [exact HM'|]. split; [| split].
        * cbn [w_r ir_ret]. apply (cell_write_other _ _ _ _ _ _ _ HRC4); rewrite ?length_Z_to_le_bytes; cbn; unfold sep, INF_FRAME, INF_SCRATCH in *; clear - Csp CS CfS; lia.
        * apply (LX_step0 v s c r _ c1 _ HX NH NB); cbn [ir_in ir_ret];
            [ destruct s1; exact Ewr | destruct s1; exact Ewb | destruct s1; exact Efl
            | replace (is_mode (iset_back s1 (-1))) with (is_mode s1) by (destruct s1; reflexivity); exact Hlive
            | replace (is_mode (iset_back s1 (-1))) with (is_mode s1) by (destruct s1; reflexivity);   (* E12: fl_guard *)
              destruct Hmd as [E|[E|E]]; rewrite E; reflexivity
            | reflexivity | exact Xret | exact Hmsg' | destruct s1; exact Ehd | bk3 s1 Hmd ].
        * split; [exact HF'|]. split; [exact HV'|]. intros _. exact G8'.
      + unfold same_blocks in *. destruct s1; cbn in S1, S2, S3 |- *. split; [exact S1 | split; [exact S2 | exact S3]].
      + apply (MFRAME_store v (ir_put r) (ic_next_out c1) (ic_next_out c1) M M4); [exact HF4 | clear; lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
    - (* [comment removed for export] *)
      exists R', M4, (arm6p_pc (is_mode s1)).
      split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
      cbn [arm_post w_s w_r ir_put].
      split; [reflexivity|]. split; [| split].
      + split; [exact HM'|]. split; [| split].
        * cbn [w_r ir_ret]. exact HRC4.
        * apply (LX_step0 v s c r _ c1 _ HX NH NB); cbn [ir_in ir_ret];
            [ exact Ewr | exact Ewb | exact Efl | exact Hlive
            | destruct Hmd as [E|[E|E]]; rewrite E; reflexivity   (* E12: fl_guard *)
            | reflexivity | exact Xret | exact Hmsg' | exact Ehd | bk3 s1 Hmd ].
        * split; [exact HF'|]. split; [exact HV'|]. intros _. exact G8'.
      + exact (conj S1 (conj S2 S3)).
      + exact HF4.
  Qed.
End LenFast.
End FXG.
