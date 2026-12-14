(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateGarbBase InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflatePHead.   (* E13 (      ): hob_inflate_fast *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require InflFfHead.   (* E13 (      ): ff_ok_head *)   (* [comment removed for export] *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
     InflateGarbFast InflateInv InflateInvKit InflateInvRun InflateInvFastC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout InflMem InffastModel InffastSafe IfShape.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import IS6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflArmLib6b. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflArmLib6d. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflNeed6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflDec6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import InffastCtx. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import IfSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import IfSpec6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflA_Len3.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_InflA_LenF () := KReplay.lz_vm "#%E]I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t/t5icall!t#xregs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C!vuV4D17b3J6U:InflA_Len39len_factsC!wof:!wo&Inv4RINV!tt`8InflCtx65cv_NI!srnOI!srh4LMEM00K!{Hs2iw01!ueeDec65LFIXc!ye25Logic2eq00C8!u2VPropExec4getrK!{4D!|I>1Z!|B/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!yrmZP!srjLVARSC56Stdlib6ZArith6BinInt1Z2leC!z5s7ir_hav!t#yleft!uD>t!tCxbits!{b83and!#6d-!zV60!t`vs_sane!{u@1!tEt8is_w!xFx!t$$siz!t$znex!y,h6ZIface7arr_len!t{t9is_windo!#3MmWN!#7Z8or!zWi!v2/ge!w,h!#>:-CINV!#9k9x!#@l=4bool!uWi!t\-6tab_ok!#==s8codetype02!u$r3cat!|bxcodes!t$t:is_lencode!t&{bitsK!yMA1!{'sc!#4-Y!#Bd47cofs!zA~pe03!w@t;is_dist!xEx!t''bitsI!#EZU6CatSim6msteps!#L}^D6U6Segs6u8s6u_segs!#G;`mkst!#F6@7Z_to_bv!u'g7s6u_romC;!zg^!#Ov+F3FXG8lf_tower!xet6ir_ou!#D7<3sub!#<3lsp!#J;Y9!#J;$Tac6reg_in!#4%<list!#L23!sF31!#4iA2!uji6ic_ret!z}W5Hoare6ret_ok!wHmR0!srjic_sp!yM=add!t7i8IMG6_TO!#O+i9INF_FRAME!svi;INF_SCRATCH!v+=pow!sC<6modulo!w]m!#ROj4ic_S!sqjcv!sqk5ic_I0!{wmI!{wnP!tfnP!tfnWB!tfm!srk8ic_flush!sujcv!suo7ic_TOT!wJj7cv!stn8ic_hooks!xCmfa!srnf!sri6cv_opq!ssi9ic_nofastI!#cc<!wfj6ic_o_Z!ssjoffimg!thoS!ssoI!ssoP!ssoW!~hmd_fZ!#F7Y6SymAux3sep!t^pS!stpI!stpP!stp!x6pZ!vVpZ!vVpZO!stp!vVpS!u`pS!y8pS!u`pI!tjpI!tjpP!stnsp47!sti9ic_Sbel!#k4j6lm_ro!#PMeRod6:rod6_clear!tli5lm_sc!sr`3IS6;is6_scalarsK!#9QU3J6S8ISLayout7is_ptrs!#tZu9iset_head!t%t3w_!#FAmh!#Vni7lm_lens!#>-ZMemRel5cell!#j><3na!#]:>!sE$!x:u7!#l$$s!vGmwork!tux!t#[!tu58lm!#ps\!#4K8winC!$$R7not!#3kli!#{^t8ic_input!~&wc!w#mo!tpv6ir_!upz!#k\t9ic_outbuf!yfmz!{hj4izs6!temf!#=-i7iframe6!#53loutc!#8T`4cell!#4ulleftc!summap_f!uWa6mapped!tbqZ!suqS!suqP!suqW!#3Bs7ir_hold!t#x!$7hj!t#05ir_in!#p/;=pow_lt_mono_rI4!sM&9micromega:ZM!s1';!sb%!td$!$4E>list00K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!$KB72eq!t<8!sr-=!sr0C!xi<4find!uvI3!{8<>pow_pos_nonneg!sN<:pow!sJ&K!{]M2!tmD5Psatz06!sOK2!tLN1!|c@3!sD@2!|cF8!z^E!#Mo<!$Yc&2!skE7!tZF5!y>+5Lists4List2In!}d=prod00K!sFA1!#9Yh;saved_slots!$4m@;bv_unsigned!$$S<op!$_\>Z03!sD,!v,%7ListDef6Forall02I!#jb\Ex28sidecond00C!sobc_denot!$3Sc3mkEC!#Tt;ap!$4]eNoVals!snd2F0!udeF0'K!x1j1K!$fk?5Instr;branch_!sX$5K!$[^c4e!~}%!soj1!v'k5!sok3!soa6region01!$_ieed!#Jy`<cell_read_at!#Ye78eq_ind_!#=D69SatDivModCZ_mod!#<4%!#<;<!#=V51!#5a<mul!$76<of_na!$AH<9mod_small!u-6;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!w;9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#d}?!#I#F3!#>UD3!$Ji_3rdn!#@'C1!$u^:?!s<26BvBase=bytes_le_to_Z!u]F6!u]E4!z}<7add_0_r!#>'B1!#=:`9scs!#=;i=!t`%_o!|X$!#J?73and!#7u[!#8f33!u%d7pins_okI!t`j0!#7wevv!uMd8vb_go!#@]f8f!spk7rg!sp$I!#<$g!#Epa7flat_ok!#E&<snd!t1a6sok!t0@fst!#4/J>Riscv!sE+8store_ok!#;b<to_na!~1e>symex_!t>'!$=&2Peano2le00!tX34Znat5Nat2Z6inj_le!#9QA7!#<s%!zpe!y~&!zpe;!us&oun!#eP`;InflArmLib63ilS!thd4RVal!#EY`9sym!%40%1!}Ibsentry00K!smh!t\b!uN-!#3&a3run!yZe!uK$!t_%!~i<6length!#5%aregs_ok!#4db_reg!#8<echang!#Kb[!so-sr_pi!$+U\!so%5sr_i!#7wbinv!v~d4s_pc!sia9mem!#C8_!v2+_log!#H5V7CatExec6wbytes!#GmRZ_to_le_!sc&!#DU56!#Q$$!%,<=N00!#_Q@5bv_eq!#ht9x01!#RH;tra!z+c6s!$~Y$!{bc:!$ja$_sub".
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (             ;          step 1): no cleanup pass in lia *)
(* [comment removed for export] *)
#[local] Transparent bkv sbv.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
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
Definition LOADl (w : iw) (lf : Z) : iw :=
  mkW (w_s w) (w_c w) (mkIR (ic_next_in (w_c w)) (ic_avail_in (w_c w)) (ic_next_out (w_c w)) lf
                           (is_hold (w_s w)) (is_bits (w_s w)) (ir_in (w_r w)) (ir_out (w_r w)) (ir_ret (w_r w))).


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
  cells s6u_segs M P0 1 1 NO (arr_get (mem_ob M P0 NO)).
Proof.
  intros M P0 NO Hmap HP0 HPN i Hi. rewrite mem_ob_get. unfold cell, mbyte. cbn [rdn Z_to_le_bytes].
  replace (P0 + 1 * i) with (P0 + i) by lia.
  pose proof (Hmap (zw (P0 + i)) ltac:(rewrite u_zw_small by lia; lia)) as Hx.
  destruct (M (zw (P0 + i))) as [b|] eqn:E; [| exfalso; exact (Hx eq_refl)].
  cbn. f_equal. f_equal. symmetry. apply Z_to_bv_bv_unsigned.
Qed.

Lemma mem_ob_prefix : forall M P0 NO put f, cells s6u_segs M P0 1 1 put f -> (forall i, 0 <= i < put -> 0 <= f i < 256) ->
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
  cell s6u_segs M a 1 v -> cell s6u_segs M' a 1 v -> M (zw a) <> None -> M' (zw a) <> None -> M' (zw a) = M (zw a).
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
  Hypothesis IFAST : inflate_fast_spec6.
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
    LMEM v (mkW s c r) M -> LFIXc v R -> getr R 13 = zw (cv_ZP v) -> LVARS v (mkW s c r) R ->
    6 <= ir_have r -> 258 <= ir_left r -> ir_bits r < 8 ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1af0))) M s6u_rom) (mkst R1 (Z_to_bv 64 AddrU.f_inflate_fast) (lf_tower v s r M) s6u_rom)
      /\ getr R1 10 = zw (cv_ZP v) /\ getr R1 11 = zw (ir_out r) /\ getr R1 1 = zw (addr! (AddrU.f_inflate + 0x1b34)) /\ getr R1 2 = zw (cv_sp v - 256)
      /\ (forall k : reg, reg_in k [1; 10; 11; 12]%bv = false -> getr R1 k = getr R k).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflA_LenF ()) [] "#4v[p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p'4g0000g001Qg002jg004Cg004oS10g005MS11g0062S12g006WS13O1O1S14O1S15g007<S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g007_S1?Q!sv&8!sd%@O1pB1!tv%8Ap,1vf4f3O3g009SS1Ag00:gS1Bp,1vO1g00<3S1C!s4%!sN&=?p,1vg00>LS1Df6f5f4O3f2!sC$?bS1E!s}%O2g00@nS1F!t]%AHS1Gf5g00BJS1HQ!ug$BmS1IQ11!uX$1!u[+JO1S1KO1S1Lg00CKS1Mg00CgS1NQ15Q1LO2dO3!t0$DJS1Og00EOS1P!tw%O1S1Q!t]$F[S1Rp,1vQ1Df9f8f7O3f6!sA$GgS1SQ1IQ!t;%Tg00HCS1Uf8O1O2Q!sB&!td%;O1!s|%Vg00I\S1Wf9O1!tM$K5S1Xg00KQS1Yf:O1!s]$!wf$Z!sG$LjS1[Q1Fg00MES1\g00McS1]f=!sR&3O1O3Q1[!s%$Sg00O<S1^g00OZS1_f=!t]+!s2$g00Q4S1`!s>%O2!s_+Q!sZ$RNS1a!sZ-!s2$Q!sU2FQ!tU$ShS1b!s1%U;S1c!sJ%g00VVS1d!vi&3Q1[g00WbS1e!s`%!st&Q1^O3!s82!s[+!t7&\!ti+f0O2S1fQ1Xf0!sN,2O2S1g!u6/X<S1h!s_$cf?O1f1O3S1iO2Q1XQ1i!wY'2!wY$S1jO1S1kO1S1lO2O2!{@%i201ipB1120!u2%YOS1mQ!{:'Q!{5+<!uS'ZcS1n!tC$!u#%Fg00[=S1og00[]S1pg00]3S1qg00^OS1rg00_bS1sf>!wW$a<S1tf>!v\&bXS1uf>O1f0O4g00d4S1vO3Q1Sf0g00dTS1wQ!sV&!uy$i213extpB012!w~$[g00ehS1xQ1t!w[$1!te$!tq0Q1oQ!tg$g6S1yQ1rQ!t]+hRS1z!t]+ioS1{!t]'Q!tX+Q1wQ!sL&!tS$!tL,xQ1z!tD%O2!s$3!tS$>!s%$[g00kLS1|g00lPS1}g00m]S1~p,2fxf<g00n_S20Q1<!w}-1!#5#,1!s84!s>+7O1S21O1S22O1S23O1S24!}9$25O1S26!}G%!s$/S27O2S28f;g00oES29O5Q!t\'0Q!tW3!t6%1!s54!tc+1Q!tO%:!t95!tC/;O2S2<g010QS2=p,1vf?f=f;O4Q29O5!~8&FQ1=Q1Gf0Q1HQ15!tV'4O1S2>O1S2?Q1MO3S2@O2Q1QO3S2A!s_<1!s_&BO1S2C!s_&DO2S2EQ1Og011fS2F!x1&!tN=3O1!sb&GO2Q1O!v;4!s2-!w79HO1S2IO3S2J!u\?!#7z$2K!t<&L!t<$g013>S2Mg013[S2N!}S'lO2S2OO1S2PO3S2QQ16Q1!xb$R!{\%g014gS2!|[$15oS2TQ2RQ2GQ!s/&@!s/'D!s/&!tZ0JO1S2UO1S2V!t]$g016OS2WQ2RO1O3!s$%S2XO2g016oS2YO3S2Z!uR,2f1O2S2[Q1Gf>f1O2O3!#3}&21kpB112!|>-i232R1!|j$3O2f8!#6-&]f?!#8L7Q1^Q1_f@!#8B,@!#7f$@!#8=4Q1a!sP-a!sP7!t<%b!#6O%!sS&!#8%-Q!#7|-@!#7|3@!#7|9!#7Z+Q!#7U'B!#7U%2\!#7U$2\Q!#7=-!#78'Q!#737?!t]&!#5;5Q1q!#56%AO1Q1tfA!u>%ufA!#5+7!sG%!#5+1[Q!#6M$@O!#6M=Q!#6H'!t8$z!t8'{!t8:z!t87xQ1z!t5%O!#6>5!xW1A!xW-!tA$`!s9%!xW5!sP,a!sP7!xW1A!xWBA!xW4A!xWNC!xW']!xW&]!xWO@!xWGB!xW%B!xW'B!xW:B!xW=A!xWI!t8$z!t8'{!t8:z!t87x!xo0!xU1!#;m+Q1|Q1}!#:$'@Q28f?Q!#:<2<Q!#93%CfAf?!#93/!#8X-2EQ1OQ2F!tE&!sF%J!s+$QQ2RQ!#4X'!#4O$B!#4O-!#4J2!#4D'0!xR-_fC!zQ-C!z#%C!zQ9D!zQ-D!sP%D!zQ<D!zQBD!zQ4D!zQNF!zQ'^!zQ&^!zQOC!zQGE!zQ%E!zQ'E!zQ:E!zQ=D!zQI!t8$z!t8'{!t8:z!t87!zQ$D!zQ9!x'1E!x'-!t?$`!s9%!x'8E!x'BE!x'4E!x'NG!x''_!x'&_!x'OD!x'GF!x'%F!x''F!x':F!x'=E!x'I!t8$z!t8'{!t8:z!t87x!xC0O!#3TFDQ28fC!#3T<GfEfC!#3TDE!#3TGF!#A1$`!#3WOafG!z$-G!z$%G!z$<H!z$BH!z$4H!z$NJ!z$'a!z$&a!z$OG!z$GI!z$%I!z$'I!z$:I!z$=H!z$I!t8$z!t8'{!t8:z!t87!z$$H!z$7!wW4I!wWBI!wW4I!wWNK!wW'b!wW&b!wWOH!wWGJ!wW%J!wW'J!wW:J!wW=I!wWI!t8$z!t8'{!t8:z!t87x!wo0O!~WEHQ28fG!~W=KfIfG!~WEI!~WHJ!#?,J!yQ1K!yQBL!yQ4L!yQNN!yQ'c!yQ&c!yQOK!yQGM!yQ%M!yQ'M!yQ:M!yQ=L!yQI!t8$z!t8'{!t8:z!t87!yQ$L!yQ5!w21M!w24M!w2NO!w2'd!w2&d!w2OL!w2GN!w2%N!w2'N!w2:N!w2=M!w2I!t8$z!t8'{!t8:z!t87x!wJ0O!}[CLQ28fK!}[=OfMfK!}[EM!}[HN!}[K!y+-O!y+4O!y+NR!y+'e!y+&e!y+OO!y+GQ!y+%Q!y+'Q!y+:Q!y+=P!y+I!t8$z!t8'{!t8:z!t87!y+$P!y+3!vV=S!vV'f!vV&f!vVOP!vVGR!vV%R!vV'R!vV:R!vV=Q!vVI!t8$z!t8'{!t8:z!t87x!vn0O!|ZAPQ28fO!|Z=SfQfO!|ZEQ!|ZHR!|ZK!xP:U!xP'g!xP&g!xPOS!xPGU!xP%U!xP'U!xP:U!xP=T!xPI!t8$z!t8'{!t8:z!t87!xP$T!xP1!uk:T!ukGV!uk%V!uk'V!uk:V!uk=U!ukI!t8$z!t8'{!t8:z!t87x!v'0!{;@TQ28fS!{;=WfUfS!{;EU!{;HV!{;K!we7V!weGY!we%Y!we'Y!we:Y!we=X!weI!t8$z!t8'{!t8:z!t87!we$X!we/!uMCZ!uM%Z!uM'Z!uM:Z!uM=Y!uMI!t8$z!t8'{!t8:z!t87x!ue0!z2>XQ28fW!z2=[fYfW!z2EY!z2HZ!z2K!wG@\!wG%\!wG'\!wG:\!v55!s~@]!s~%]!s~']!s~:]!s~1!xE,]!xEI^!xE%^!xE'^!xE:^!xE:]!xEF\Q28f[!xE=_f]f[!xEE]!xEH^!xEG!sD%!#;l%!wE7_!wE%_!wE'_!wE:_!uu,!sm7`!sm%`!sm'`O1f1!sm-1!sm&`!sm%!x+,a!x+Ib!x+%b!x+'b!x+:b!x+:a!x+F`Q28f_!x+=cfaf_!x+Ea!x+Hb!x+Q!w74!v/$t!v/'u!v/$3!v/-4!w7&c!w73d!w7Ie!w7%e!w7'e!w7:e!w7:d!yF0!tH$e!tHIf!tH%f!tH'f!tH:f!tH:!t`&!xW>dQ28fc!xW=gfefc!xWEe!xWHf!#6|J!vB$g!vBIi!vB%i!vB'i!vB:i!vB:h!y+-!t7@j!t7%j!t7'j!t7:j!t7:!tO$!wQ>hQ28fg!wQ=kfifg!wQEi!wQHj!#;O_!v1'l!v1%l!v1'l!v1:l!v15!s~@m!s~%m!s~'m!s~:m!s~1!w/&m!w/BlQ28fk!w/=ofmfk!w/Em!w/Hn!#:9_!v/'o!v/%o!v/'o!v/:o!#3q/!sm4p!sm%p!sm'p!#:97!sG%!zw,q!vnBpQ28fo!vn=sfqfo!vnEq!vnHr!#8{Y!uy'r!uy%r!uy'r!#8{7zfs!uy0tO1O1g017Op,1vp,1CO2g018\Q1Gg019]S2h!#Ki&!$:/1Q!$IY%!$5r%2dO3S2iO2!sv$:i!sv,!v1$Sg01<5S2jQ2jg01<Rg01=aS2k!t>$?1S2lO2Q!$9U&!s[&X!s7+g01@CS2mQ2K!$<I&!s%/!$:X%nO1S2oO1S2pO1S2qO1S2rO2S2sO2!vQ$\g01@`S2t!t#+!st$9O1S2uO2S2vQ1^O3S2wO2S2x!tj$A@!uA2XQ1^Q!$L1'2S2y!t{'j!s=+!$=:02Q!ti%z!tu%{O1S2|O1S2}O2Q!tk,Q2t!sg-ZO2S2~!t^%30O2S31O2S32g01BL!ta6g01CWS33!tf+34!tf,!s='!$>z82|!tg$35!y2$!s$$S36O2S37!tm2!sn+!vM$38!tm&9O2S3:O2S3;g01Db!tm9EnS3<!tm,=!tm-!s=&!#Ro'!v6&S3!}M%!$OJ$7O1S3?!sJ-S3@!t'$!#SL&!y6+!xn$3AO2S3BO2O2S3CO2S3DO2S3Eg01G:!tp9HFS3F!t+,G!tp-!s=&!#TX'!tp+H!tp'^!sB-S3I!s{$!s7&Q!tU'JO2S3KO2S3Lg01IR!tU2S!tU%J^S3M!sq,N!tU-!s=&!#gb+!yW'eQ!#4$%\!sB+!wc&O!s=&!sb,^!#h@'!{5+!su,1S!sg,!}#/2BO1S3PO1S3QO2S3R!#75'!sh$!u#,!yD-!t@'!yD%S!tH&!s$'S3Tg01Kj!u{9M9S3U!u{,VQ1SQ!s7'Q1TO2S3WO2S3Xg01NH!sj9OVS3Y!tf,XQ!s4'!uP-;O1S3ZO2S3[!tc%\g01Pd!sw2!sz,R3S3]!sz0!s4&Q!sg%!sU2S?S3^!sU0^!sU5!sR&TKS3_!sR0_!sR0O2O2g01UXp!#7S-VhS3`g01WD!s=0XQS3a!#3V+2}!s<$Y^!uO-3a!~/,36!sF$Zk!uo/!y2%!|~-b!sZ$!}d5!#:7$g01\8!sf5!{|-c!sf$!|Z5!sf+]E!tn2!{W5g01^R!ua0_`S3dQ2M!s%$!#8#&2kO2S3eQ2lO2S3fQ2jQ2k!s4&g!v604g01`!#4b-3dQ3fQ3g!v<04g01b0!sL/b!sO-!v144!uI+c>!s[/c!s[-!u~4!s[,dL!t^8!v+44g01eZ!sR1!uR-!u84fh!sR>!u;5g01h6!sX>!u85g01iD!sX>!u88j!#5_-!vv&!u/,!v|@k`p!v|4!sa/!w&>ln!tv1!s^0!tv8n<!sX2!tg3!v0:oJp!uV4!sa5!tA5!ty'20!~Q-!u\'!t83!sg@1f!sg-1S!|5-!#81,3P!#>9$hO2S3iO2g0234!s^137Q3f!s@$4!xT$Q1Dp+01Wp+01Vp+01UO3p+01Sp+01PO4g025Q!s7$O1g026b!s[-X!s`,O3S3jp+01Tp+01Q!s^$7n!s7$!w]+g029;!yc,!#9g+g02:Fg02;aS3kQ3j!sQ$=6!sE'!ss$>B!tG-Y!tL,O3S3l!u-$p+01R!sR$?PS3mQ1}!s=$!#At>2>O1S3n!vS%!#Ki%S3pQ2Kg02@TS3qQ3qg02A3S3r!sL%s!#DH212!sm$O1S3tO1S3uO1S3v!#K`$hQ1\g02ARQ3kQ3!#P{&7g02Bk!uE-Z!uJ,O3S3wp!wR'SO4Q!u@+V!#D6B1Q2UO1S3x!#D4+!uG%yQ2KQ!u0%25!tf-D9!tf$w!tf-ER!tf-[!tk,O3S3zp!x]'T!tf/W!tfE!w%%!tc1{Q3?Q!w#$Q3sO1S3|O1S3}!sg-1!s/0!#@M$~!so1!#y@&s!u?$z!u?-Fa!u?-\!uD,!{D%!yR$U!yC$GnQ3OO1S40!uI,Y!}A-!#MF%3qQ3r!}Q-!#zb'Q3k!t4&]!t9,O3S4!u`&O7!}z+HG!tb$41p!x^'V!vg/Y!#3Z,!tD3B!tD/g02ISg02JmS42Q!t7,g02L!|5/^!td,O3S4!up$!x=$W!tE/Z!#48,!tE1g02MOS44g02NgS45Q43O!{>/P<Q42!s;&!tN&QW!tN-_!tS,O3S46p!wL'X!w@$Rcp,1v!s;$!sn$6O1O3g02Sn!sj-`!so,!x%%!w#$Y!sg$U:S47!sj'\O2g02VH!sb-a!sg,O3S48p!v,'Z!se$WVS49!u{&]!{'$e!z<,!z$'S4:O2!zf'!s%%}O1S4;O1S4<O1S4=O1S4>Q2FQ45Q48!s]$5g02XY!tY-b!t^,O3S4?p!v8'[O4Q!tT+^!tT&2}O2Q4>Q1W!sz$?!sz+Yh!sz-c!t#,!v9%!vE$\!uR$[7S4@!s:$!#?`$!vw$\<!sd-d!si,!sd%!vG$]O4Q!s_%`!#BA/3g02]K!se-e!sj,!se%!uS$^!se+!#Ep03g02^Z!se-f!sj,!se%!u>$_!se+b!#<w53g02_i!sk-g!sp,!sk%!uE$`O4Q40!sn&d!#<C5!#ZB&!u[%E!yW'eO!#]3'=Q1G!t&$Q2LO2Q2!$2i&!sA0!#YF%Z!$k4$4AO2Q1O!ul+O1S4B!s]>IQ22O1S4!$mm%4DO!$nN$!tQ6!$mL,!$r492qO1S4E!#5r0O1S4FO1S4G!tU@!#Yu'!tW&HO2Q1GQ!#[}'4HO2S4IO3!sg83!$p^%4J!s]3JO2S4K!#P=+!#`6<p+01hQ2!}U$!#h5<p+01kp+01i!sN$!#`EC!sQ$!u~$!#`HAp+01j!$HGM!uy'h!y3=iQ!x}$!xo7iQ!xY<i!xY%!wv7i!wM$Q!wM4i!w-$Q!w-1!sa1j!tZ=j!tZ=j!tZ=j!tZ:j!tZ3!x`Al!x`&k!x`@op+01m!sN$!x`Hm!x`Kn!x`Vl!vi=m!vi=m!vi=m!vi:m!vi5!s_1n!t==n!t==n!t=:n!t=1!w~@20!w~&o!w~?23p+021!sN$!w~G21!w~J22!w~U20!vL<21!vL<21!vL921!vL3!s]12!sx=2!sx:2!sx/!wDA4!wD%23!wD@7p+025!sN$!wDH5!wDK6!wDV4!v/=5!v/:5!v/1!s[16!s[:6!s[,!vbA8!vb&7!vb@;p+029!sN$!vbH9!vbK:!vbV8!uj:9!uj,p!y+$1!#N~,2=p+02<!uC$!sF%:!wI5;!#=_&Q!#=_%!%+d$Q1U!sc$!uK,!s[71I!%12$4M!sc&N!sc%!#k6-44!so'2!sqB3xO1S4O!sq&P!sq$g02a8S4Q!t[J:O1S4R!sh&S!u@&Y!sc0!s`912Q1KO1S4TO1S4U!sh&V!uE,!#NX%g02bQS4W!uJ0!#7J&!z3?=!z3&<!z3@@p+02>!t'%!z3G>!z3K?!z3V=Q!x{1>!wF9>Q!xe=?!xe;>Q!xO&Q!xJ%?!t&<!x40?!x46>Q!wn6Q!wi%?!wi3!t,1?!u1>@!u1;?!u12@!u19?!u12@!u16?!u1>@!u1/!yrAA!yr&@!yr@!~q$B!t%%!yrGB!yrKC!yrVA!w@>B!w@;B!w@2C!w@9B!w@2C!w@6B!w@>C!w@1!t'1C!tR2D!tR9C!tR2D!tR6C!tR>D!tR,!xjAE!xj&D!xj@Hp+0!xD%D!xjHF!xjKG!xjVE!va2F!va9F!va2G!va6F!va>G!va/!t%1G!t%2H!t%6G!t%>H!z`,!wb?I!wb&H!wb@Lp+02J!s}%!wbGJ!wbKK!wbVI!v82J!v86J!v8>K!v8'!un%1A!$X14!uj$!x]&SQ1^!s`&!$qI%!$&i'U!s;1!$#y$j!sS,!sH1!#s^&!s}/4!s}7W!s}:!sS'!sH1C!s}0!$3G$2cjS4X!sU+!tH1!t6%!tr+!wx%!ss&S!s5,!#|$,!tl+2M!sF/!tT-!u?3!uB+Y!s>-X!s5,Q3Z!s}-1^!|u&!sO+!s5+!#sB&!sn,!s$9!{LAN!{L&M!{L@!tB$O!t7%!{LGO!{LKP!{LK!z&-O!z&7P!z&:P!z&+P!z&BP!z&7P!z&:P!xT+P!z&;Q!y}%P!y}@P!y}+P!y}1P!y}B!tO3!u:3!y}1P!y}1P!y}<P!y}1P!y}2P!y}?!wW1Q!wW:Q!wW+Q!wWBQ!wW7Q!wW:Q!v-+Q!wWBQ!wW@Q!wW+Q!wW1Q!wWB!tO3!u:3!wW1Q!wW1Q!wW<Q!wW1Q!wW2Q!wW;!~TAR!~T&Q!~T@!wl$S!t5%!~TGS!~TKT!~TP!yD%S!yf:T!yf+T!yfBT!yf7T!yf:T!x=+T!yfBT!yf@T!yf+T!yf1T!yfB!tO3!u:3!yf1T!yf1T!yf<T!yf1T!yf2T!yf=!w@4U!w@+U!w@BU!w@7U!w@:U!uo+U!w@BU!w@@U!w@+U!w@1U!w@B!tO3!u:3!w@1U!w@1U!w@<U!w@1U!w@2U!w@9!}~AV!}~&U!}~@!t-$!uG&!}~GW!}~KX!#EzM!yO-W!yO+W!yOBX!yO7X!yO:X!w~+X!yOBX!yO@X!yO+X!yO1X!yOB!tO3!u:3!yO1X!yO1X!yO<X!yO1X!yO2X!yO;!vi1Y!vi7Y!vi:Y!u@+Y!viBY!vi@Y!vi+Y!vi1Y!viB!tO3!u:3!vi1Y!vi1Y!vi<Y!vi1Y!vi2Y!vi7!}8AZ!}8&Y!}8@]p+02[!t1%!}8G[!}8K\!#GfP4!t''!xx4\!xx:\!wO+\!xxB\!xx@\!xx+\!xx1\!xxB!tO3!te+!xx8\!xx1\!xx<\!xx1\!xx2\!xx9!vR1]!vR:]!u%+]!vRB]!vR@]!vR+]!vR1]!vRB!tO3!te+!vR8]!vR1]!vR<]!vR1]!vR2]!vR5!|JA^!|J&]!|J@ap+02_!t/%!|JG_!|JK`!#E\PW!t''!xa7`!w8+`!xaB`!xa@`!xa+`!xa1`!xaB!tO3!te+!xa8`!xa1`!xa<`!xa1`!xa2`!xa7!v;4a!tj+a!v;Ba!v;@a!v;+a!v;1a!v;B!tO3!te+!v;8a!v;1a!v;<a!v;1a!v;2a!v;3!{tAb!{t&a!{t@ep+02c!t,%!{tGc!{tKd!#CRS4!t-&!vy&c!xJBd!xJ@d!xJ+d!xJ1d!xJBd!tO+d!xJ-d!xJ:d!xJ1d!xJ<d!xJ1d!xJ2d!xJ5!ud1e!ud@e!ud+e!ud1e!udBe!ud+e!ud-e!ud:e!ud1e!ud<e!ud1e!ud2e!ud1!{-Af!{-&e!{-@ip+02g!t'%!{-Gg!{-Kh!{-P!ws%g!ws@h!ws+h!ws1h!wsBh!ws+h!ws-h!ws:h!ws1h!ws<h!ws1h!ws2h!ws3!uD1i!uD+i!uD1i!uDBi!uD+i!uD-i!uD:i!uD1i!uD<i!uD1i!uD2i!uD/!z7Aj!z7&i!z7@mp+02k!t%%!z7Gk!z7Kl!z7K!wS-k!wS+k!wS1k!wSBl!wS+l!wS-l!wS:l!wS1l!wS<l!wS1l!wS2l!wS1!ta1m!ta+m!ta-m!ta:m!ta1m!ta<m!ta1m!ta2m!ta,!y4An!y4&m!y4?31p+02o!t#%!y4Go!y4J30!#ECL!vp+o!vp+o!vp-o!vp930!vp030!vp;!sO,!s5+!vp/!sE%!xQ-!t411!t411!t4<1!t411!t421!t4'!w|@32!w|%31!w|@5p+033!s}%!w|F33!w|K4!~2Q!vC'3!vC13!vC<4!vC14!vC24!vC'g02eA!s>,5!sw$Q2Wg02ehS4YO1g02fTS4ZQ!s3&g4S4[Q1\!s3%RS4\!s3'h0S4]g02hTS4^!s;'i?S4_g02i^S4`Q4`g02j>S4ag02j^S4!&Q6$2kIS4cQ1\!$aa&O2S4dg02klS4eQ!sA%2KO2S4fO4g02lSS4gO7g02m3Q!t;&Q4aO2S4hg02mUf0f2g02nGS4iQ1oQ1vO2S4j!wM$og02naf0f!vV$vO3dg02oM!tM$^f1O3O4S4ki244__ffpB2124i258__varmap!s8$5i265__wit!s5$6!w[$!$cn%2KO2f0i277__arith!sI$7Q2W!vc$Q!vk&Q!vf&Q!va&Q4]!uB,_Q!vM$Q4aQ!vC$!u{&1^O2S4lg02olS4m!s<&3ZO2S4nO4Q4gO7Q4hQ4k!u-%!tz%!tq'!y7$!sS%of0!td%O5!yf,!xm%!yO%!yE/6!yd$3[O!$}#'30SS4p!sH31XQ1^!wo&q!zw07!sF/!t$-8!zG%!{n+00!#Ru&!sl%rQ3`g031;S4s!s\,9!%ev$pB0000i282Ha!|B$8Q!sW$!sh'm!sX0!t60!sR$!u6$!v,%tQ4qQ4o!tp&!u`,!s+%S4u!t$&!tT%3Z!tM,!tG%S4v!tJ0!sh0!sF$wQ!%CG%\Q2TQ4Yg031_S4xg032KS4y!{o$334S4z!x]$;O2S4{Q!s?$Q!s:%3|O2!s1'rO2S4|O3O3g033]S4}O2!yw'O3!yy'g034IS4~!t'%4gS50Q1\f2O2S51f1Q!s5%3O2S52O4!zG'g035ES53!zL8!s=:!zz?g035iS54!uu$!&Ow%2S55Q4eQ!zt+S56g036LS57Q4`!{tC!ss&1!ss+8Q4eg036nS59!vP$fQ1<O3S5:!t-&O8Q!t$'!u99g037QS5;!uUTQ4lQ4m!ta'!vk$<!uK+=!u>B<Q4eQ58!ts'7!tsBQ!tn^5!~~'56!t6/!sw9!u/J!v|'S5>O7S5?O8O8O8!#40:i294__x!&Ro$9i2:4__x!#;5$:i2;4__x3!s4$;!|;,1Xf!#4C$S5@Q1Xf3!|j$S5A!#34&!#;?%f!xu$B!sV$f3!#;Z/!{G%C!sd&!#;v'5CQ5A!~G1!}i-9!s+$:!s+$;f0!#3T/;!#4|$!s2'!#<S%;O1f5f6f7O6!#6Y$i2<6__sat!#6i$<i2=!s6%1!s6$=i2>!s6%2!s6$>i2?!s6%3!s6$?i2@1H!s1$@!#=v25!#=v05O!%7r&p+01HQ!$tn'34!u~&\!}>%85g038LS5D!s9%O2g038lS5E!s6%f1f0O4g039LO3S5F!$sK'38Q2jQ2O!w,%GQ4>g03:^S5HQ1<!$ki/20Q15f!#@Y%S5IO5!vt%i2A1o!vm$Ai2B1r!s1$BQ1[!t2,5!t2%!$~+38O1S5!$>r$1O1S5KO2S5LQ4>!%=P'O5!so<j!#3#$M!sU$p!sO>!%&V'oO1S5N!t;'OO2S5P!ug%;HQ!%#|21Q!%'i&O1S5Q!t-C4T!s|%RO1S5SO2S5T!t%&e!$q83!s/$!$q655U!u<GUO1S5VO1S5W!s\%XO2S5YQ4>Q!%%C/!&eW71Q23!tF3!tN,Z!tN=3u!w5%[Q4>Q4F!sO=24!sO%\Q4>Q2M!#Xu'Q3?O2S5]!s`>{!s`%^!s`$!%+S=!s%2KO1S5_!uH62S5`!t==!v]$2S5a!tw&!%D[+IQ1!u;&b!v/>t!sI%c!t|63v!sB%d!x>>:O1S5eO2S5f!{$$y!tx>!x\$gO2S5h!sR${!sR:2uO2S5i!t`3!|f%jO5!t+6ZO2S5k!w8=1Q!}W,O2S5lO5!#L?+!s$3!#NY@!$dw%3!$dw?3;p+039!sN$!#NYG!$dwJ3!$dwK\Q1\Q!#5y-:Q5GQ4>Q!#5J+!#5E$!#5@58Q!#4n?8Q!#4^98Q5P!t1$Q!s?5T!s?$U!s?5!~R$!}k48Q!}[:8Q!}K%!}:48Q!}&%!|<48Q!|+%!{n48Q!{^%!{H48Q!{5:8Q!zz:8Q!zo%!z^18Q!zS%!z-C!so-9!wAA9!wA;9!wA;9!wA;9!wA;9!wA;9!wA;9!wA;9!wA;9!wA;9!wA;9!wA;9!wA89!wAF!~GA<!~G&;!~G@?p+03=!sN$!~GH=!~GK>!~GJ!uh+;!yPA<!yP;<!yP;<!yP;<!yP;<!yP;<!yP;<!yP;<!yP;<!yP;<!yP;<!yP;<!yP8<!yPH!sm-=!vx;=!vx;=!vx;=!vx;=!vx;=!vx;=!vx;=!vx;=!vx;=!vx;=!vx;=!vx8=!vxD!}HA@!}H&?!}H@Cp+03A!sN$!}HHA!}HKB!}HS?!y/;@!y/;@!y/;@!y/;@!y/;@!y/;@!y/;@!y/;@!y/;@!y/;@!y/;@!y/8@!y/F!sk-A!v];A!v];A!v];A!v];A!v];A!v];A!v];A!v];A!v];A!v];A!v]8A!v]B!|dAD!|d&C!|d@!{h$E!sN$!|dHE!|dKF!|dSC!xl;D!xl;D!xl;D!xl;D!xl;D!xl;D!xl;D!xl;D!xl;D!xl;D!xl8D!xlD!si-E!vB;E!vB;E!vB;E!vB;E!vB;E!vB;E!vB;E!vB;E!vB;E!vB8E!vB@!|-AH!|-&G!|-@Kp+03I!sN$!|-HI!|-KJ!|-SG!xQ;H!xQ;H!xQ;H!xQ;H!xQ;H!xQ;H!xQ;H!xQ;H!xQ;H!xQ8H!xQB!sg-I!v#;I!v#;I!v#;I!v#;I!v#;I!v#;I!v#;I!v#;I!v#8I!v#>!{PAL!{P&K!{P@Op+03M!sN$!{PHM!{PKN!{PSK!x6;L!x6;L!x6;L!x6;L!x6;L!x6;L!x6;L!x6;L!x68L!x6@!se-M!ud;M!ud;M!ud;M!ud;M!ud;M!ud;M!ud;M!ud8M!ud<!zrAP!zr&O!zr@Sp+03Q!sN$!zrHQ!zrKR!zrSO!ws;P!ws;P!ws;P!ws;P!ws;P!ws;P!ws;P!ws8P!ws>!sc-Q!uI;Q!uI;Q!uI;Q!uI;Q!uI;Q!uI;Q!uI8Q!uI:!z<AT!z<&S!z<@Wp+03U!sN$!z<HU!z<KV!z<SS!wX;T!wX;T!wX;T!wX;T!wX;T!wX;T!wX8T!wX<!sa-U!u-;U!u-;U!u-;U!u-;U!u-;U!u-8U!u-8!y^AX!y^&W!y^@[p+03Y!sN$!y^HY!y^KZ!y^SW!w=;X!w=;X!w=;X!w=;X!w=;X!w=8X!w=:!s_-Y!tk;Y!tk;Y!tk;Y!tk;Y!tk8Y!tk6!y$A\!y$&[!y$@_p+03]!sN$!y$H]!y$K^!y$S[!vz;\!vz;\!vz;\!vz;\!vz8\!vz8!s]-]!tP;]!tP;]!tP;]!tP8]!tP4!xJA`!xJ&_!xJ@cp+03a!sN$!xJHa!xJKb!xJS_!v_;`!v_;`!v_;`!v_8`!v_6!s[-a!t5;a!t5;a!t58a!t52!wlAd!wl&c!wl@gp+03e!sN$!wlHe!wlKf!wlSc!vD;d!vD;d!vD8d!vD4!sY-e!sr;e!sr8e!sr0!w6A!%zl%3!%zl?3kp+03i!sN$!w6H!%zlJ3j!w6Sg!v%;h!v%8h!v%2!sW-i!sW8i!sW-!vXA!%xd%3!%xd?3op+03m!sN$!vXH!%xdJ3n!vXSk!uf8l!uf-p+026!t6&!t3&!%~w+p!%k{$!sC-o!%yZ+p+02!%TL/4!%tw,p+01d!sC01!%f,042!uk%p+01a!sO02!%_b<43!$;f$!s]%^!s]03!%ZU044!t-,[!sO04!%VB045!sO;5!%VG<46!tW'g03<CS5mg03<dS5ng03=mS5o!w1%45g03?4S5p!s[$g03@9S5qQ!$N{$1\Q2O!s/&!$5a'!s5%!&4K+!sD%U!sD1!v`$7!sE,F!sE0!vJ%!sE,1W!s61!v?%!sF-Y!s61!zT$!t,/<!t,1!su,WQ1\O1!'uF&!s$5g03@VS5r!s0$A^S5sg03BbS5tO4S5uO3S5vg03CgS5wQ2Yg03E0S5xg03EbS5y!&:70!s%j4>O1S5zO1S5{O1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69O1S6:O1S6;O1S6<O1S6=O1S6>O1S6?O1S6@O1S6AO1S6BO1S6CO1S6DO1S6EO1S6FO1S6Gg03FkS6HQ1TO1S6IO4S6JQ2TQ!yf$H4S6KQ5yQ!sh%LQ2}!}t$!v=-!sn%MO1S6NO1S6OO1S6PO4S6Q!sm%Q!v~$Q5xQ6PQ6HQ1VO1S6RO4S6S!sH4HQ1I!&g9$6!t^$U!t:,!t$%!sc$WO1S6XO4S6Y!ty+I=S6Zg03JFS6[Q6LQ4:Q5OO3S6\Q6[!u:$!ur$]Q1^!t3$!v}$^O3S6_O2S6`!tZ&6ZQ!sX,!vQ$aQ5X!$>e+!$B]&S6bO3S6cO2S6d!sb'K!tG&!vB+!ty%eO1S6fO4S6gQ2WQ5nO1O3S6hO3S6iO3S6jO3S6kO3S6lO3S6m!#5c$1Sg03KMS6nQ5uQ6IO2Q!s1&GO2O2eQ!~J,!s<$JO4eQ5m!vp$vQ6QQ6lg03LRS6!sN,!$At%!&A='!|^'!s0+p+02Gg03M]S6p!}y11\Q1F!s9,8O1f0O3i2C1zpB012CQ!$_6,47O1O2S6qQ!$_-04!+9S%!$_-24!$]v2000S6r!$]K/!sO%:!$^y-!tG$8S6s!$^v:4:!s~2!sU$tg03N;S6u!#5T,uO2S6v!$^<&!&?T&2S6w!s|'!sH$x!sH'8!t{3y!uv&2rO2S6z!uo,2r!uh,s!s\3{!uY02r!uR5|!uR1s!uC3}!$a>&hO2S6~!tF,3h!tF+3i!tF270!$aF0h!tF471!$aF0i!tF272Q6u!&qM173!xZ'!&rd+74!s:'!sH$5!u>'~!t`36Q4tQ4uQ4vQ4w!uJ'AO2S77!uJ-A!uJ,B!sh38!uJ1A!uJ59!uJ1B!uJ3:Q6u!&[I,uO2S7;!u$'!&w&+!xt+2v!tR3<Q1\!$jF3!$c+$!v+$=!$jKH5<g03NlS7>Q!$_r'!$]':!uS$9S7?!}Y+f0f0O3!uK$9S7@f0!}j&EO1O1!$Zy&D8!$ZY$59!s8$Di2E!s8&6!$[5$Ei2F!s8'!s\%Fi2G!s8'!$[9$Gi2H!s8'!$[;$Hi2I!s8'!tu%Ii2J!s8'!u%%Ji2K!s8'!$\Y$Ki2L!s8'7!s8$Li2M!s8'8!s8$Mi2N!s8'!u&%Ni2O!s8&7!u&%Oi2P!s8'!u&%PQ2t!#?o-mQ2Kg03OSS7AQ1Zg03P0S7B!#=4$7CO2S7DO2S7EO2g03PPS7F!se-7Eg03Q3S7!&uY$!{?%W!#5G+7H!z\$!sV-O2S7I!#J+$!sC3!#4V$!tU$!|+&JO2S7KO2S7L!tM$Q^S7MQ7HQ7I!s+$Lg03RGS7N!s4$HQ4ip-0Q7HO2O3g03RmS7OQ!$bU&!xw$i2Q1x!y8$Q!s9%!$_,$SRS7P!$bI$0O2O1i2R1y!sM$R!sS%S7Q!#8n6Q4i!#8d/O2Q7EQ7Kg03T0S7R!tK'!s%-2m!tW$!tR'!s18!sJ$Q1\!t,%g03TVS7S!t|+U9S7TQ2m!t|&4O2i2S1m!sc$Si2T1n!s1$TQ2KQ2K!tr&2KO2Q7DQ7JQ!tf87A!tfE!sJ$!tf+Q!ta'Q7TQ7A!t\,!tW%!tR&!x;$!vF'!xD$UQ7C!z%%U]S7Vg03VBS7W!tY-BQ7B!tQ;W!tK'Bf0O1!t;&QS7XQ4>Q1ZQ7UO<S7YOBOBS7ZO<O6Q6qQ6rQ6sQ6tQ6vQ6yQ6zQ6{Q6|Q6}Q6~Q70Q71Q72Q73Q!#6w177Q78Q79Q7:Q7;Q7<!#71%!zZ%[!#71+7J!#71'7K!#5]2\!#71/7J!#714]!#71/!sh0!sF$^p-0!s%5!x66!$t>&Q4x!$ss/4=O2S7_!s:1<O2S7`!s:'{Q!$t0$S7aO3Q!$t08Q4~!sR$!s+:!#8%$7O2S7bf4!${X&O4S7cf7!s5,!s23!sh45O2S7d!sM/S7ef7Q52O4S7fO4f!tX2!sM%f7Q5!sR$g!s|,!s@+!t-/6O2S7h!t-1iO4O4O4S7j!#:3'!$qkt!$s[$KO2S7k!#:g%g03VaS7l!sc7f9O6S7mO7S7n!$sQv5<!td-:O2S7o!#<M'!s^?7o!s^,3PO2S7p!$uI'S7q!tyZ!uz::O6S7r!s[R;O6S7s!s[R<O6S7t!uqBpQ4eQ!$z4+0Q2pO1O3S7u!uy+!u}%v!$xKze!w@&22O2!wu'!uH:=O6S7wO7S7x!t\~!t\$19!t\D>O6S7yO7S7z!t\vg03WES7{!wl$!s+$!%3K+2!s%?!':0-!s$/S7|O2!sk'lO2S7}O3!s{05R!sN%~O2S80O3S81!|#,2zO2S8!v2C?O6S83O7S84!v2C!%2oFVO2S85!tS$!#GP'!s}+!$}f%!s$'!#Gi@!s+$:!s+$;i2U4__x4!s4$Ui2V4__x5!s4$Vi2W4__x!s\%Wi2X4__x7!s4$Xi2Y4__p!$~`$Yi2Z4__p!#=J$Zi2[4__p!$~`$[i2\4__p!t0%\i2]4__p!t0%]i2^4__p!t0%^i2_4__p!t0%_!#;^M1[Q5Bf7O2S86!#F-$f1!s5%7Q1Sf7f6O2O2S88Q1[f:Q1[f;Q1[f<Q1Xf7!'<J%!sH%9!se$XQ1^!sf%:f>O2S8;Q1[Q8:f@O2S8<!#G9%2jQ2jQ7|!yX$Q!y@%=!s]%>fBO2S8?Q1SQ1Vf6O2S8!$~Y+f7O2!tI&!'9%$8A!#?<-!s+D!%%&1!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_f0Q2xQ31Q3:Q3IQ3HQ3G!%8{'4G!%8{%S8B!#c@%G!%Jz,!$sj,!#e%'!'GB'!sf+!#Go$GO1p+0!&q3$Lp+03>p+03@p!$]<&Bp+04=OE!zk$!#M5$D!s+$!s8%F!s+$G!s+$!%&M$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$Pi2`!#MG&!#O9$`i2a!s8'!#O9$aO4O3O6O8Q1nQ4ZQ1@O1S8CQ8C!#mm&?Q8CO1S8Dg03WhS8E!#\`%6!#i;%6nQ!#hX$7Q!#hSj8O!#hS?!sE,!#]E'Q!#hS-!sF-Y!s61!x9%!t,-!#hS6!sE$!#hSBQ5rO3Q5sQ5tO4S8FQ6LO2S8GQ2}O2O1Q4>O4g03XiQ8Cf0O2S8HO!#o\$\g03YKS8If0O1Q6nQ8FQ6PO2O3O2i2b2bs!~j$b!#a=5Q!#a=0SQ6kp+03mQ1S!#av&R!#b%+P!#b%7S!sj1YQ6j!#Jrq!#Xs5!#Xi,!#8\V!%76$!#8b%!}L$J!%7A&8KQ!%<BH<Q!%E$'6TO2S8L!%<&+!#90?!tC$Xf0!tH&M!'Xj$6T!#LC/9f0!z'&E!~N$4:O!}$%!~0r!xX-X!xX,U!xX8Y!xX1`Q6iQ!#fw%!#`h'\Q1eQ1SQ5Pf0O!%Y@$!'T?,6^O2S8N!#h%%4:O2S8OO2S8P!#Qa%C!#8-&!#XF+!#rE&O!%Z6+!#Ve$!%Z6/!%j,'!}$+!~X+O!&-Y0!%jW/49!#6V'9!sP%!%jW,SQ1!&F'%!#g@$S8Q!#Zd&!t&$!%:w%!sM%!st$<!s8-!s|%!+yS%!uK$8=!#aN,S8RQ2x!sB+1^Q1_p+04!+ck,!s5&Q1`!s?+!sV0ap+04B!sV+!s5'!sV&!&Z`$2Q3TQ3XQ3\!s_-!yn$!+\R%X!s5,!%R|84!+Wv%X!s5,!#jS/!+XW%!s^5F!s^1F!%<d'Q32Q3;Q3EQ3LQ!'JR%OQ7~O2!yC$l!#>E%S!'J>0!#mH/L!t&$!#mE1!&ND+!#lE0NO!#mE3!#mB5O!#mB4!#m?;OO!#m?3!#5>5!#52%!#hk$Q!t~/!s4$!#hh%R!th>3Q!ta@!sb0128!#6:/!#6R-6u!'U]0Q3N!#hf+3S!tP2!#6t'!#6w5!#U}%1f1!#Us,8T!#74Ag03ZHS8U!#7PT7{!#;#$ZlS8VQ1\Q!s+%5<Q7}O3S8WQ!#Jw$X!#LB%7}!s7$O3!%I;0!t2EQ55!%Y1&}O2S8Y!si%8X!%K34!u>\Q8W!t2&5OO2O3S8Z!tu]!#6J$[!tu%!t,24:!t,%\!#Sz+!#L=GQ!#J%%eQ!#Hi%MQ2Mf0!#Hk-]Q8SO2f!#75&jf!'W|$S8^Q8]!~e%!sd,f!+zB%8_!uh$S8`!%\5$!s_$2!u9$Q2jQ8_!#8Z%a!|d2!#Hq%f0!#G>4f?O!#EG$7i2c7__sat!#mG%ci2d!s7&!#mF$di2e!s7&!#<+$ei2f!s7&!#mD$fi2g!s7&!#mC$gi2h!s7%!#mB%hi2i!s7&!#mA$ii2j!s7&!#=/$ji2k!s7&!tg%ki2l!s7&!w7%li2m!s7&!tx%mi2n!s7&!tx%ni2o!s7&!tx%oi2p!s7&!tx%p!#<N'!#v6,Q8PO2S8beQ8bei2q3CfZ!x?$qi2r3CP!#3B$ri2s3CI!s3%si2t2C!#hU$ti2u3CZP!s3$ui2v7Rhold6!#P|$vi2w5!s7$!s5$wi2x5Rbit!#E+$xi2y5CTOT!s}%yi2z6Cflush!s6$zi2{3CWB!s3${i2|3Hw!#kF$|i2}3Hw!sM%}i2~3Csp!s3$~i304Rl!#iK$30i314Rpt!s4%1i324Rhv!s4%2i334Rnx!s4%3i343Rpl!s3$4i353Rn!t,$35i364Rout!s4$6f{p+01P!#M\'Xp!'RR&Lp+01Hp+032p!$Bf&ap!%t]&lp+02kfsfrfqp!%nd%30!%ni'np+02cOE!#A$/1!}\$cg03[O!wx,1S8dO6!|8,!#BU%LO2S8e!|9&f!s?-]O2S8g!ss$!|M'Q8g!|N,e!|N&h!#C>7`!#C>0dQ6h!#Hpp!#VR+!#8}2!#8hC!#5IO36O2S8i!#7@1!#7>B!#\H94O6S8j!#6qPbO2S8k!tN&!#6[R!s+$Y!#Yv,!#6=%!uL%lQ8]O2Q1ef3!#5v+bO2Q!#5k:!#W@$!%tZ$5PQ!%Ka/XO2S8mO2!#S2,!#65%p!&3y$!tl$!#Jis!{5$!zw0aO2S8n!t_$!zw,n!uO&!zl9d!zl1!$4u'Q!$3a,8OQ4>!$=X-!s0'p+02H!#K[%!#JI,!$3T&!#T]'!$%%$012C!#Qbq7?Q7@f0!t8&!$%z,!w2r2t!uV-7EO2Q7F!s80Q!$#\-!#M[,S8oQ1X!sc2S8p!#I6$!sC4KO2S8qO2Q7MQ8oQ8p!s+$qQ7N!s/$o!$#<%8oO2O3Q!$#72!w%$QQ1XQ7Q!wu7!#|l&!#OJ,7EQ7KQ!#z:w7[Q7\Q7]Q!#x~X7a!#xD%!#y70!#y+13!'Ym$O2Q4|O3S8r!#x{3!#x}F!#w='7b!#x^:!#wz+2O4!#xA3!#x^$!sW/7if7!#x-%4O2S8sO4S8tO4O4S8u!#wz|!#lP'S8vQ7mO7S8w!#pzv7k!#lD/S8x!#Z^F!#nI$5VO2S8y!sa+z!%mp[!#w/=!#vl<!#vQA8yQ4eQ!#v>28{!#v>~Q1\Q2:!#t`'S8|Q7wO7S8}!tD~!tD$5J!tD-~Q7yO7S90!tDw!#t;/o!tD,91Q83O7S92!#sx_!#sm$!$$V'S93!#spe!s+$U!s+$V!s+$W!s+$X!#?B%B012!#Ip$[!s+$\!s+$]!s+$^!s+$!#rpQ1SQ1^f2O2S94f7O2S95!#rz%!,Hi$96Q87O2!#rq58Q3BO2S97!#[c$S98!#rt+8O2S99f>O2S9:Q1[Q99f@O2S9;!#^h'!sJ%<f!sj$=!tV$V!tO%>Q!#rH~!#rH[8B!#r+Z!#;E%!#r6~!#r6B!s+$`!s+$!#qv/!#qn-8DQ!#qa38G!#Vi$!#n]$Q!#nQ+Q!#nL0f!#nL$!z@$!#nF6gO4eg03\0!#C|$O2O6!s$/g03\QS9?!sZ/!$Re%JQ6mO3O4S9@eQ9@g03]Y!sk$!t/'6Q8FO3!sU'g!s/'!$SN'!$T;'!$U6%Q!$V%'!$VT'6J!$SQ+!s$/S9Af0O4Q!tg+6Q8FQ9AO4S9BeQ9Bg03^hS9C!$_W/8Q2LO2S9D!'bT648Q4AO2S9EQ4BO3S9F!sG6DO2S9G!,W`$9H!sG5!'M#%LQ1MO3O2S9I!sR&J!sR52GO2S9KQ4GO3S9L!t<6!t{$M!$cY+!%m1%S9N!sS6NO2S9O!$c]8!$S|$!sa$P!sa6PO2S9Q!$ca+!t6+R!sS6SO2S9S!$ce+!sS+T!sS6VO2S9U!$ci8!tc-VQ3`O2S9WO2S9XO2S9YO2S9ZO2S9[O2S9\O2S9]O2S9^O2f9Q9CQ9FQ9^f8!s1$HQ9]f7!s1$JQ9\p+042!s4$LQ9[p+024!s4$NQ9Zf6!s1$PQ9Yf5!s1$RQ9Xf!sG%TQ9Wf3!s1$VQ3`f2Q1M!$<'$!s$1!u`,9DQ1O!#{~+8!#{~k9O!#{~?!sE,!#pQ'Q!#{~-!sF-Y!s61!#5I$!t,-!#{~6!sE$!#{~P9_Q6L!'K?29E!v=&9_Q6a!sD4G!sD-]O2O1S9`!sG0IQ!s72K!sX-HQ4FO1S9!s~5M!sL-G!sD4O!sD+g03_CS9bQ5yQ6MO1!s-$NO1O2S9c!s^4Q!s|,5yQ6VO1S9d!sL4S!tJ-X!sD4U!sD,!tE%3qQ6eO1S9e!tM%3qQ9!s6$f!tU%g!si&3`O2!s$5S9heQ9heg03`LQ9_!zB%2TQ5D!#l'$aUS9iO2S9jQ!&/a$9iQ2KQ6LO4Q2TQ!s=/1ZQ6a!s=54CQ6]!sT6L!s=9!&DI%9!sp63QQ6G!t/6MQ9c!s=6OQ9d!s=6RQ6X!s=6UQ9gO4Q2WQ9j!zs9S9kO3S9leQ9lQ9!#{5'^Q2OO2S9mQ1X!&,r2!s%~!s%ek!$=r8!s$;S9n!sKE!s$AS9oO1S9pO2S9q!#yl%[Q6wQ1X!#59+!sE%rO2S9s!sH&74Q1X!#5L+!sH%tO2S9u!sH&3V!sj$!#5_&6TO2S9vO2S9w!sH&1!#~<,!#~Q$9x!s|$!s8'Q1IQ9nO1S9yO2S9zO2S9{!sc0!#6G&O2S9|!t>$F!t`0}O2S9~!sY0!#6k$!t>%:0Q1X!s8,Q!t6$:!s@$2!ts1!$$F,:3Q!$[R'!s[,4O2S:5!t81Q!s[-6!#}R+!,|X&2Q9o!wJ$:7O2S:8O2S:9!tE1!$j#+S::Q!$#E':!$:^&:;O2S:<!s[0!#8\$!s[&=!#\p+!tz,>O2S:?!vg1<!vg+:@!vg$<!vg/:AO2S:B!sY&8Q!uC$!ux2CO2S:D!#>5$:EO2S:FO2S:GO2S:HO2S:IO2S:JO2S:KO2S:LO2S:MO2S:NO2S:OO!#=v$mQ9q!$$+/!u@&P!$$/2!$+_%!$$/3!'hS$!$W|0:Q!$$25=!$nN5:R!$$5;=O!$nN4:S!#l^k!$6ST!#TU]!$H='!#l=93O6S:TO7S:U!$7#H!#]5%WO!$6tH!#Sh%-!+i}'SQ8=f0!#{Q$S:V!wE&8_!#kr5Y!#P@$!#kJ,3C!#z\&!s+$!#g>l:PQ:QQ:RQ!xVj!xYs:T!xsX!&Lo%!$Um-qO1O3S:!x-'Q8jO7O7S:X!xmI8W!$=Y+!#37$Y!xxQ!#Yb$!#Y5+[f!+x^$Xf0Q2sO2!&Hc$S:ZQ1XQ8_!t3$!y05!#Vn$f0Q2wQ8R!y92!#q]wO!#K+$sQ:OQ9CQ6wQ9r!yMt!~}~!~}2!#ar%!#fv':[Q!~e%\!#_U+=!xAIS:]!~>-X!-5_&:!&RL$:_Q5B!x/5S:`f0Q3:!#?b'p+03A!~<~!~<~!~<~!~<@!#|U%<Q8iO3S:aQ4eQ!~7+S:b!~:+c!$H&LeQ!~/+S:d!~2cQ2jf0Q36!+mG&:e!~='f!&Y&$!#3I$g!~?>39Q34!y<2!~?~9uQ:NQ9CQ74Q9t!yPqQ:]Q!{]%!#ci+p+03B!{]~!{]~!{]~!{]JYO3S:h!{]2i!{]+j!{]+!{0k!+zS'S:k!{0'lQ!z~A0Q2y!x]2!z~~9wQ:MQ9CQ3VQ9v!#:?~!#:?d5=Q:T!#y&-!#9gKm!#9g,ff1O2!#9Z9nf0Q3W!#QR'p+03=!|{~!|{o!|xs!#}lE!$Z7%TO2S:!$vp&!we-!#92E!$Z'K!#J51f1!,4_%TO2O2!#8i$!$Z82!#J1'3V!x?~!x?+!|]&{Q:L!s/$xQ9!+fC$!#6Uv!#yNG!$/g2!%%Y-!$/p-}!$/k%O3S:p!$/m3S:q!$/nC8s!%%N=!%$w?!$/Z%hf2Q7bO4!sc1O4!z}C!%#6D!#8hF!&vu&2z!#VO$rQ5<O3Q7>!$~Z&nO2S:s!#Lp&!t@_!#Rl$:r!#9t't!$/$~!$/$Q:s!$/$5!tnC!$}%D!${mD!$y',!#3;E!#P[%y!$+y+:u!$'g$S:v!$'r~!$'re8!%]u$\Q2jf7f1O2f6!$cI&f8!$'g$!$'b&[f=Q!$']&Q!$'C$?!s0+A!s0&<fC!#5V$7!#_R%w!$'4I!#5}0!$':x@Q3>Q3=!#b|+H!#b|'x!#a[%HO!+}k-!$'VBH!$gV'H!$'L$Ep!+j+&i!$'L43C!$'Lx!#88%~Q:K!s/$|Q9}!#IozK!#i-'p+03?!#Io~!#Iop!{qE!#:@5_!#:I58rO3S:yO3S:z!#:;5{!#:;8!#9W%8!s6B3!$BH%8O2S:|!#~-$f!#;-67df8!$dx,:}f8!$C=$8!sM1h!sM1~f8Q7c!$#-%!#BiX8vQ7rO7S;0!#;1k5NO2S;1Q7k!#;+$!%:U'!#:ye;1!srJ!#:\S!#OJH7pO3!#OG/Q7t!#:eF!$AhD!$@lD!$?pD!$?C,:d!$?C0!#:Qfi374__x8pB0137!#:_G!}cM1[Q94!|8$;!$wo+f8f2O2f7O3S;!#:f&9O2S;4!#:d&!#Rj%3f9!#Ri%f=O2O2S;5!#a5+!sX$6f?O2S;7Q1[Q;6fAO2S;8!#lq+9O2fCO2S;9!t5$V!#;u$Xf8!#[Z$;:!#;?O!#;ES37!#;KF!#;E/JQ3GQ:x!#y<%HO!%2fNH!$?`'HO1!#8R-!#;9$Up!,&=%!&sO$!#;9,p+04>O!#8]$!#;>w:2Q:J!s/$0Q:!t`$O!#LP~!#LPH:z!#8g2;;!$cc+!$S=C!$RID!#4'I!#6O%!$QZ'!#3|C{!#4F~!#4FXuO!$Lc~!$Lcj95!#42+1!#42+<Q98Q9:Q9;Q9=Q9>Q!#G7~!#G7S!$KK&:x!~i\!#3S'!~j0!~e:!#F}}:5Q:I!s/$3Q:4p+01K!~e~!~eA!#WH,!%W]D!#V1D!%ThD!%R3,!#Q$&!#P~~!#P~`88Q89Q8;Q8<Q8?Q1Xf6Q9y!$/,0!s+/S;=!{{~!{{@!$3U$!#;p]!{{+M!{{7O!{j%!{vy9Q:H!s/$6Q:8!#OurmQ:nf0!$87+HO!%7C0!+dS$2!sD,p+01D!#i0~!#i0~!#i0a5>!#hSP!#\>$:7!#\>'!#h[UXf0!,bB'Xf1!st$!|N4Y!+=q+!wn'!wz3C!#hk~:<Q:G!s/$:Q:;!zbz:x!zR,!}E$!zD~!zDl!zAY!%JbN!'`c,!%JWF8MQ5@!yW/!%JF'!vu%4=O!%JFw!y?&?Q:F!s/$=Q:>!#=n~!#:U6!#IL+y!%q6G!#Zj%6!s64!$vp7!#Zn'6!#ZG,;>f6!#Zn$6!#Zn2!sM-f6Q8s!#Zkc!$AN88O6O7S;?!#?aB!t#;xQ7m!#Yk[8|Q7r!sd]~Q7s!sd\91Q7t!sdE!$qM-=!#Kfo!#BQ<!#B?D[Q94f6!#kR%6!#l0%Q8:f:!s0+<!s0&>f>O2Q8@!#Xs%6!#B_<!#B\W!#BV;!#BJ-!%S_'!#BA-O2Q:x!#KMR!sm+!#BP0!#KH3A!wS$!#h~~!#h~u!#4HEp!%~XS!#4D'7h!#3m$!#3\,!#4g31!#4g;8s!sb3!sn4!#4{$2!#4WH!#3x[7mQ!%&_F!#X0~!#X07!#Wf0!~|~B!#NO+i384__p!#eN$8!ygN!%qC$!#3G$f8!%qB$6O2O2Q!#NCY!#N=GpB1138!%o/8S!~C7!#3%$!#NRP!#3$9!#NR~!#NR3BQ:E!s/$@Q:A!#wIzD!$]h'p+03@!#wI~!#wI~!#wI9!#v_:!#4`/!#ub2!s=,!#B`6:}!sP+7bf8Q!#vw$!s:+:~f8!#BFK!#ulg:r!%2}&UO2S;@!#fC$!$1gK!$1:\!#uBa:s!#uB~!#uBb!$31@oQ4mQ;@!$18&;A!#7g+!#uoup!#ugv;2Q;3Q;4Q;5Q;7Q;8Q!#tJ%Tf8O2Q!#t@~!#t@YCQ3=Q!$0Jf!#5I-!$0SBp+04?!#t@~:DQ3`Q9CQ8QQ:Cp+01[!#hY~!#hY?!#s},!#5I-!&B%=7bf3!#CK+O!%IY9!#Cl+7Q!%ID$!#u&~!#u&-!#5e&!$@Y%~O2S;B!$'ja!$?bu;B!$?bU!#5_~!#5_+!#52-!#v[~!#v[o!#vH1!#5,$7O2Q!$>`~!$>`[:x!#4x[4!#mR3a!#4t<!#vOz!%8H8!#A9%!$|<,g03b^S;C!%8P%9!%8Pk:O!%8P?!sE,!%$++!%8P-!sF-Y!s61!$~`+!%8P=!sE$!%8PP;DQ6BO2S;E!$}A$;EQ9p!$Fi&!%#c';CQ;DQ6CO2S;F!sO&F!sO>DO2S;G!sO&G!sO>EO2S;H!sO&HQ6T!sO;FO2S;I!sO&I!$K<$!sO8MO2S;!&XM%;J!tI>NO2S;K!sO&K!sx>OO2S;L!sO&L!sO>VO2S;M!sO&M!#op$!sO8WO2S;N!sO&N!&+v-!sO2eO2S;O!sO&O!tI=9!sO$P!sO&P!ul=9fO2S;!&&,%;Q!sx'!%:G8!s$%S;ReQ;Reg03ccQ;DQ!%:H$7!y~$2S;SQ5E!s4%Q6BQ9pO4S;TQ2TQ!s@0C!s@&U!s@4D!s@&V!s@4EQ6TO4S;W!s@4FQ9yO4S;X!s@4M!st&Y!s@4N!sZ&Z!s@4O!s@&[!s@4VQ:7O4S;\!s@4WQ3ZO4S;]!s@4e!st&^!s@39e!tj&_!s@4f!sZ&`Q2WQ;SO1S;a!}x=S;bO2S;ceQ;cQ1MQ3`eQ3`eg03dm!#5$%:!#5$k;!#5$@;!#5$1;!#5$1;!#5$1;!#5$1;!#5$@;!#5$SQ;aO2S;deQ;dQ9Cg03f7S;e!%Q%%:!v>&;!v>l<!v>A<!v>2<!v>2<!v>2<!v>2<!v>A<!v>TS;fQ5Eg03g@S;gQ1oQ6\Q2YO4S;hO4S;iQ1[Q!vN-!sU$Q!sP&_!sP&jO4S;k!sP?c!sP&lO4S;m!sP?[Q!'+$%ZO3S;nQ1vO4S;oO4S;p!s^EZQ2VO3S;q!s^&rO4S;s!s^D5gQ5eO3S;t!s^&uO4S;v!s^EeQ6^O3S;w!s^&xO4S;y!s^BaQ5XQ5SO3S;z!s^&{O4S;|!s^ESQ6bO3S;}!s^&~O4S<0!%<r$<1O2S<2O2S<3O2S<4O2S<5O2S<6O2S<7!%<^$!#8M$8OO2Q!%{A$3[O2!%<n/<O!so$8!%<n2=!%<n9>!%<n5<9!%<n5?!%<n5<:!%<n;?!%<n5<;!$/B~!$/BA!%;bQ\!$-vV!%;Q+a!%;QH!$+7z<8Q<9Q<:Q!w9j!w<]!%:1J!&=d$:!w<QB!$~h0:ZQ1SQ8`!+j32!%9fDE!$~M{!#C:'!&+G$;f!&4Y$<<!%gd$!&+G&<<Q5O!+oa%O2eg03hGS<=!sV$\O2eQ1op-0g03iMS<>!#3]%;hO3g03ijS<?!#3~,g03joS<@!sL-S<AO4Q!sv%<AO2n010!s#$20101eQ;ieQ9CQ;kQ<7!&QN6[Q1f!vz$N!+dC$<B!%iH%CQ!%0u$<B!z2q!%0u:DO3S<C!wrwS<D!|E~!|ESj!|EI!%0U+!&FK%!+jF+<E!|SZlQ!&6\&6^!zP&S<F!|]>!%0+4DO4S<!wN%!|`u8cQ!&>@$!|h5]O2S<H!&>w$<IO2S<J!|n'H!uD/KO2e!{t&6_!|l+Q!|g,jO3Q!|b0Q!|],jO3S<L!|],L!|]6k!|]%mQ<6!#=M,mO2S<M!t`&!#Eu'6b!tf+N!z@t!z=Z\!#;rN!zC+!&N^%XO2S<OO3S<P!zK+Q!#<6P_!xI+f!&=%%<RO2S<S!#<C7!%EX1CO3S<T!t'$!#3&sU!#3&~!#3&Qc!#3&Rk!#3&3V!#3&Yf!#3&+!z|,W!#3&>!%D03CO4S<X!t:$!#<d~!#<d'aO2S<Y!yc&ZO2S<[!~z'Y!u</\!~z-c!~z7l!~z>lO3S<]!~z,]!~z6m!~z%pQ<5!#<Y9!#<\&!&L{/!u%$!,'v$S<_!#[W$7!$`?$og03kLS<`!tc&;Q1Of0O1g03lLS<aQ2MQ1Z!&Lq$1S<b!/AL%O2!#=[-!%gM$!t$3Q!s{+:Q1Q!&$y$1vO3S<cO2!#4\~!#4\M!$Ql:[!s@<iQ:TO7O7S<d!#ng+!sR9!,$,B!|l,JO3S<e!|o2f!%_DT:^!s+$kf1O2O2S<gQ1[Q5B!}$+!xx%h!xx&i!%<O:0!#An4j!tE$!#K2r9CQ75Q<c!#D/q!xv3!#x<%!x{+!#O'F!&tH&!wG;Q75!,9T&!s+$!v3lg03llS<k!|J,!}~'4>Q!#E?~!#E?]<f!#D_[<i!#8I:Q!#D5xQ7Gg03n<S<l!&JT&Q4>!#Md$!%{H&!|6%mQ7O!#ep%<lQ7B!'`=$nVS<n!s`+!sX'!'J&%!,C`'<o!'I1,!{E~!{EUd!{EI<m!{EyO4S<pQ1=!#<V&!{C'5HQ1<f0O2S<q!#\\$<q!#:d/7CO2S<rO2O2p+02Lf1g03o8S<s!sq9!wL$tO2S<u!st$tQ<rO2S<v!#:D$!s<,^!#6&$wQ7MQ<uQ<v!sB,!#<4/!&S_,ZO1S<xO2S<yO2Q7PQ<uO1!&T5@<tQ<t!y=&!te%zQ<rQ<y!'Qp82j!'SXEj!sS&!'Qp42j!'Qp8S<{!uH-!#3_'!z{%!s5&O2Q7CQ<xQ7YOBO<O6f0O4Q<w!#ab/?!{L%|!#ab2@!#ab9A!#ab6}!#ab5B!#ab6~!#ab;B!#ab5=0!$b`h!#5l5!&e/D!$?$V!&Rs%!&t>&S=!$cGB5Q4eQ<e!$0k'!#?pB!swI:h!sw+S=2!$/tH!zp'[Q1Sf0!&tN$Xf1!%^m$1ZO2S=!,@6,!$~Y$S=4Q1Xf2Q8!}1%=5!$-]4f0!}}&@O2S=6!z[+f>O3S=!#4B$!#4Hqi393Hx0pB2139O2i3:2HxpB013!$2R$QO8O4!#VC1[Q!#U}-!uf%8!$n8'!#G29OQ<IO1Q!#Gs/e!#J61;nO4!#J^4o!#J^=oO3S=9!#J^'=9!#J^5p!#J^$sQ<4Q!&5\-<^O!'2S32V!#b2'!sO'Z!s;$S=:!uK9^O1S=;Q3}!#I_&=<!#I_~!#I_O!#H|D!#DCE!}$+S=!#IQJ!'$j%!vU$>!#SJ1!#IVQ<!0<t,<hO2S=?!#IO'!ws-!#B,4Q!#I4|=:Q=!#@m~!#@mS8JQ4mQ=>!#@mB=:!#@mxQ!#I/,<^Q3}!#_}~!#_}X==!#_7R=?!yk7!#jiw!#jf~!#jf~<!%$F&3?O2S=@O3S=A!#tFf!#jq%Q<h!t%$!#tN?!#MH|Q!#MC,3}!#MC0!uh%B!#MC4Q!#M>5<oQ3}Q3?!#EJ%!sb%C!#M9~!#M9Z=@!#3JCB!#M9{=D!#M9+<^Q!#M%0<^Q7B!/Lz$=EO2S=F!#M',Q!#L~'<^!#K/$=G!#L<%=FO2S=H!#=f$!s<+!sw%3?O!$=<$=IQ7MQ=GQ=H!sJ3!#KA,3?O1S=JO2S=K!#Lp$=G!#LpH<zQ=FQ=K!#Le_<{!uT$^!#Mf&^O2Q=EQ=JQ7V!zC&!#Ly%!'vt>X!zI&=CO<S=L!#L[,=IQ<|Q<}Q<~Q!#Jl~!#Jlw!#b#%!'@+H!#Ip$=A!#Ji4!#IxVQ=3!#Iy-Q=3!yo+Q!#I\6Q!#I@xp!#I9%p!#I341!$FI,=8!$%z+H!#Fn2!#Fc9=8O1Q!#j5$2VQ1ZO2O1!#I=>q!#I=6r!#I==rO3S=M!#I=+M!#I=5s!#I=$vQ<3!#I=/!#I5-5gO2S=N!#IN45eO2S=O!#IQ0!$:f$2S=P!ul9NO1S=!#l2-=R!#IQ~!#IQ~!#IQ8!#z#2!v\$SO3S=T!#Ij'U!#IjO!vn%VO3S=W!#Imj!#zr$!tj$XO2S=Y!#Iw'!t<%Z!#Iz~!#Iz;PQ=R!#=V~!#=VR=SQ4mQ=V!#=VCP!#Iz~!#Iz$=NQ4>!#Iz~!#IzYU!#IzSY!#Iz~!#Iz~!#Iz~!#Iz/=T!#wp$=[!#Ion=XQ1Z!#Io~!#Io=!#kp-=N!#E]1=N!#kZ$=\!#EU7=N!#EU%]!#EU&\O2S=^!#<M%]!#E1+=N!#<7$2O2S=_Q7MQ=]Q=^!sJ3<xO2S=`!#EE%]!#EEL\Q=`!#EEb=N!~%$i!xV$N!#jA8=_!#Dd~!#Dd~!z{%!#DdS[!#Ddi2jf0!#:u%a!#Dn0a!y0+!#Dn~!#DnY!#Df$!u-%b!#Dy-!#<{$c!#D|-!#B69b!#D|'5e!sp$!#D|@t!#D|6u!#D|=uO3S=d!#D|+d!#D|5v!#D|$yQ<2!#D|/=OO2Q<B!#DR+e!'cC$=e!uB9OO1S=f!#f}-g!#DR~!#DR~!#DR8=!&P3'=hQ<E!#CN]=ZO2S=iQ<F!#C2~!#C26eQ=g!#C2~!#C2SVQ4mQ8[!#C2Ce!#C2~!#C2%O!#f-~!#f-\h!#C2Si!#C2~!#C2~!#C2~!#C20WQ!#e{$j!#C2oZ!#e{~!#e{@!#ai-=O!#C22OQ!#aa$k!#C28O!#C2%l!#C2&kO2S=m!#:[%l!#Bf,O!#aa,nQ7MQ=lQ=m!sJ3!#aQ$o!#C2%l!#C2LkQ=o!#C2cOQ=O!#C2&O!#aQ'!#`p0n!#C2~!#C2~!z{%!#C2Sj!#C2oeO2S=p!#C20p!#`z~!#`zccO2Q<K!{7&!#@P9c!#Bl'6^!uZ$!#Bl@w!#Bl6x!#Bl=xO3S=q!#Bl+q!#Bl5y!#Bl$|Q<1!#Bl%!$ZU45SO2S=r!#`Q1X!s>&s!uS88mO1S=t!#`Q-u!$M]~!$M]~aQ:b!$M]&=v!#C`B<Q!#`FP!vc$wO3S=x!#`F^!$Me+e!$Me%=y!x=$SQ!#`C'!t9$z!#`C;!$Wc%!$\N1={!tB$!#DLvsQ=u!#DL~!#DLR<OQ4mQ=w!#DLCs!#DL~!#DL$8mQ4>Q!$_l~!$_l~\Q<P!#]4%|!#A$f!$[k&<R!#]4F!$_Rw!#]4/8m!#A$18m!#]4%}!#A$&K!#A$-8m!#A$%~!#A$&}O2S>0!#8o%~!#@\+8m!#]4+>1Q7MQ=~Q>0!sJ3<xO2S>2!#A$%~!#A$L}Q>2!#A$b8m!z]$iQ1\Q8m!#]48>1!#zr~!#zr~!z{%!#A$S|!#A$4!$F]`a!sw+S>3!#Aq[XO2S>4!#Aq/>4!#]}+1[Q!$F]'l!z3%!$F]8=6!#8h'f>O3S>!-_7%!s+$!#B=~!#B=0!$iA-5SO2S>7!#^6-!#?s8<Z!#^6+S!+,=$!#BH?z!#BH6{!#BH={O3S>8!#BH'>8!#BH5|eQ9CQ<0!%\\%!#DY+rO2Q<N!#B7+S!+2`$>9!#Dd8rO1S>:!#^6,>;!#B7~!#B7O!#ATD!#^6Fx!#^6&><Q<V!#A>Q!#A+$!vy&zO2S>=Q<W!#^67!#@h|>9Q>;!#^6~!#^6SwQ4mQ8k!#@hB>9!#^6~!#^6%r!#^6~!#^6[><!#^6R>=!#^66!$|}w!#D4~!#D4~=x!#^6$>>!#D4n=z!#^6F!#D4x!#^6/r!#^62r!#^6$>?!#D47=r!#D4$>@!#CR%>?O2S>!&|<%!s<+!so%!#^6'>BQ7MQ>@Q>A!sJ3=JO2S>C!#D4$>@!#D4K>?Q>C!#^6crQ=r!#^6&r!#^68>B!#^6~!#^6~!z{%!#D4R>>!#D44!#CC]SO2S>D!#CC0D!#^6+!#C16Q!#Bw~!#Bw=!#<`$>7O2Q<\!{7&!#@P8>7!#^6+b!uZ$!#Bl@}!#Bl6~!#Bl=~O3S>E!#Bl+E!#Bl4<0e!%jT7g03o_!s|/!%a+$!t#$O2S>FQ;hQ2TQ>FQ;j!s/'l!s/'o!s/'r!s/'u!s/'x!s/'{!s/'~Q2WQ>F!%Wh6S>GO4S>HeQ>Hg040ip,2fxQ1}g0426S>IQ66Q2TQ1oQ2Y!s/7WQ1o!t#'S>J!s@$?Q9iO1g043CS>KQ6P!%YJ%!s>%Q>KQ6f!%YM%!s9%!sg%S>LQ9kQ;bQ>Gp+04<!%Z#%!%\'^=!%\'@=!%\'1=!%\'1=!%\'1=!%\'1=!%\'@=!%\'FS>MQ5r!%\+$Q27!,nj$4;Q29g044IQ6HQ2;O1S>NQ2TQ9iQ5y!$V8$!s4%6HQ2H!s4,L!sK-|!s=+5yQ3}!s4/!%aM&!s4&<!s40=!su,a!s/&9c!s8']!s/'f!s/'P!sA35yQ60!sx/61!s402!s403!t<,!t&+X!sF-6!sT07!s408!sb,G!s=-:!s=+9d!s/'g!sF-=!sk0>!s40?!s40@!s40AO!x>$!zq$3!s$aS>OQ2Tg045SS>Pg046ZS>Q!%]$%3}!'}e'>PQ!s=&XQ4>!'~;'!s=&]Q5e!sT$P!s=3g!sT$c!s=21Z!sT$G!s=3^!sT$!'~i%>P!uU1S>RQ3qQ9!}j$TQ;SQ!%n='!%n+'!%ms'!%mb'!%mQ'!%m@'!%m/'!%lv'!%le'!%lT'!%lC'!%l2';`Q!%l;13rQ:7!u8%!s=0!$_7%!sB8s!s=9|!s=9}!s=84;!s=9<!s=9=!s=9>!s=85z!s=9{!s=9!u-95!u-95~!s=860!s=9!v`962!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9!x:96!x:96!x:96!x:96?!s=9@!s=9A!s=%!%t>>!s$c!tB$gQ6\!s/'_!s/'c!s/&;n!s/'q!s/'t!s/'w!s/'z!s/'}Q2WQ;g!#3,2S!t<,!#@X$;gO2S>TQ!%k:$!tP%6!#4B&!s=2_O!#4'$T!s|%Q>!+F5$D!s%&9iQ1\O2S>UQ7WO2S>VQ9iO2S>WQ5EQ!s4$!s/$UQ7!s8$!sV$!,sY$O4!#xj$6f!tH&!sYC!,&|$!sY$P!td&W!ub&9S>XQ9AQ4iQ5Dg047aS>YQ4Z!+Gt$2S>Z!sy$!s9+Q!sU$O4S>[O2Q1FQ>Zg048kQ1}Q!#B;$1vQ>JQ>Lg049mQ27!#A9$g04;:Q1\Q>MO2Q>GO5Q!+I%&8Q>[O3dQ4jQ4iQ1=Q1OQ27O1S>\O2f4f3f2f1f0OL!-/;-g04;ZS>]!%wD%=!%wDk>!sE,!#B?6!sE,!#B?$!s6,!#B?$!sF-Y!s61!#B?$!t,-!#B?6!sE$W!#B?A!%wD0>^g04<`Q>XO1S>_f0!-19%!2xo%Q!2xj$4=eg04>nQ9kg04@7O2Q>_O2O2Q2YO3S>`!sT$!-1[+4!0o24B!w=%A;S>a!#I^%<Q>^Q>XO4!-3j34!0qA%4!0qA3!+@h$!u+$B@!u+&bO2O1g04CCS>cQ>^!s_$g04DK!sG&dO!0|z$!0mz&i3;1RpB013;O!-8u0!y%+>!y%l?!y%A?!y%2?!y%2?!y%2?!y%2?!y%A?!y%VeQ!xw0!xL5@!xL8Q!xG+=Q>e!xG:>!xG&=!xG:eQ!x=%Q>cQ>e!ss&!x-3!x%%!-:D?4?!t7&>!-:D>4B!uE$!sN$O!-:DE4!0sO,!-:D?4A!vA4!&4Q,pB!/A/+!z51@!z5lA!z5AA!z52A!z52A!z52A!z52A!z5AA!z5Vf!z5CB!z5B?Q>f!z5:!/1B%4?!z5:f!z5/f!ss&!z53!wp0A!wplB!wpAB!wp2B!wp2B!wp2B!wp2B!wpAB!wpVgQ>_f1!wp51Gf!$w~%!wv$C!wvB@Q>g!wv:!0{u%4!0{u11!wv'g!wv/g!ss&!wv1!~}AC!t/&B!~}@!v_$D!vE%!~}GD!~}KE!~}J!z,+C!z,lD!z,AD!z,2D!z,2D!z,2D!z,2D!z,AD!z,TQ>_f3!z&86!z&-F!z&B!&MQ&D!vflE!vfAE!vf2E!vf2E!vf2E!vf2E!vfAE!vfTS>h!|{:!/6Q%4!/6Q14!|{'h!|{/h!sP%!|{4!wd47!wd-G!wdBD!wd&E!wdlF!wdAF!wd2F!wd2F!wd2F!wd2F!wdAF!wdVi!wd:!1+l%4!1+l15!wd'i!wd/i!sP%!wd0!#5_@G!t,&F!#5_?Jp+04H!uQ%!#5_FH!#5_JIf1O2S>j!#5bE!yv29!yv$!s`2!ym1G!ym&H!ymlI!ymAI!ym2I!ym2I!ym2I!ym2I!ymAI!ymVk!ym:!/8v%4!/8v18!ym'k!ym/k!sP%!ym2!w0-H!w0&I!w0lJ!w0AJ!w02J!w02J!w02J!w02J!w0AJ!w0Vl!w0:!13%%4!13%19!w0'l!w0/l!sP%!w0-!}uAK!t'&J!}u@Np+04L!uO%!}uGL!}uKM!#@VJ!y?'J!y?&K!y?lL!y?AL!y?2L!y?2L!y?2L!y?2L!y?AL!y?T!y<:!/:l%4!/:l1<!y<&!vT%L!vTlM!vTAM!vT2M!vT2M!vT2M!vT2M!vTAM!vTTS>m!|5/m!vI%!|50!vp3M!vp&L!sH$S>n!vs+!#a[$;O1S>og04EOS>pQ!s%1!s_%1OQ8cO1S>qg04FRS>rQ!/qk%!uL'!uF%!,gi%O3Q=;Q>rQ3}!w,&!s?%3Q=QQ!sb,!w7'!w1%!sb-f!sb'W!sb0t!sb&!wA%!s='>:!sT'Y!s=/!v+%S>s!$2^+!v7$!uu3!yj+M!yjlN!yjAN!yj2N!yj2N!yj2N!yj2N!yjAN!yjVtQ>N!yj+t!xb%>R!yj>!1;O%4!1;O$S>u!vs+>Q>oQ!y]8MQ>qQ!yP;!,mA%S>v!yS5!sB$S>w!yVA!sh+x!yY5!sh&y!y\5!s@&z!y_5!s@&{!u|+!#8'$ef0O1Q>sg04GOS>|Q1\Q8!+HW$!vC3O!vC&N!#4y0?!v@<N!&7s%!vD<P!|n;P!|nEP!|n;P!|n9P!|n9P!|n0!|i$C!,hG-!%qa$!|y%!y+I1QQ!xd+!xR'!x2'!wx'!wf'!wT,g04GkS>}Q16!vQ$16f!2bI&FQ16f2O1f1!#_,$FQ1\Q5Hf3f2O2!s/%!u:$S>~!xB%!sI,!,kx$!s/$0!u]$!ss%3O1!sA$!xr&S?0Q>~!sB&4O1!t$$!sB&g04HI!#pz%3f0n20!$7`&12!s-%0i3<2b!#f;$<i3=2b1!s2$=!vk$TS?1Q!uM4?0pB113<!s+$=pB1!sO$2f!3mW$HQ1<Q2;!1`X$?3Q>o!,V0&;O!+,B&!05j$?3!uU$Q1<Q>oO2O3d!&X\%@S?4!#Jr&!su,Q1N!s2%O2dO3Q>oO3S?!&@Y$=Q>o!sT$!{\3Q!{\&P!~y%?6!xs+Af0!xr9P!xr$!{Z:R!{Z;R!{ZER!{Z;R!{Z9R!{Z9R!{Z0i3>1b!wx$>f1Q?3f0!{X+!u}-!/LP%4!/LP1@Q?3!u{9O!u{?Q!u{;Q!u{EQ!u{;Q!u{9Q!u{9Q!u{0g04Hm!#H^=!1Aj%4!1Aj?4!u9$S!t+%!#H^FSO1O1S?7!#HaF!1AmEfAQ9C!u2&!zf/!ts1T!uF$p+04P!ts+S?8!tp,1GfAQ!3u|'!s>3DO2!u7,R!#Jo+!sJ/GO2Q2I!s>5!2&S'!uX/1GfC!#\B,S!u^=Q?1Q!#3'17!#3'%9Q>!&46&27!#3'29!#3'+\!#3'1:!#3'07!#3',7!#3'%\O3S?;Q>|Q1=Q?9!#3'7Sf0!y<&!y4/C!#8t;R!|'?T!|';T!|'ET!|';T!|'9T!|'9T!|'0!~{%Q?4Q?5!u~'3!u~8TQ?9!v-$!#6'%<!v&+D!#6':S!v%?U!v%;U!v%EU!v%;U!v%9U!v%9!s=&S?=!v+2:Q?;!#91&\!v+8U!y+%T!y+1E!#61;T!v%?V!v%;V!v%EV!v%;V!v%9V!v%9V!y+6f3Q?9!#9%,!xa/Q?3Q!vU+f0i3?4Hms1pB213?!}8%Q>of0!0O2%@Q>\!s3-?8eg04IGS?>!#3H'!,RB$2?!2o&+2?!}]%2ReS??O2S?@!#Lu/Q!#LukR!#Lu@R!#Lu1R!#Lu1R!#Lu1R!#Lu1R!#Lu@R!#LuSg04IeS?AQ>OQ?!$WH$1Q1Qf=Q??O1!$5l&QO2O!/;&&?@!#8@$!w7+B!w7'C!w7-C!w7-BO2S?C!w70R!w7lS!w7AS!w72S!w72S!w72S!w72S!w7AS!w7TQ!w2&!-Wz$1Q?7f>Q?B!w2+?7!w2/CQ?7!w2/CQ2i!vs%DO2S?E!vs0S!vslT!vsAT!vs2T!vs2T!vs2T!vs2T!vsAT!vs\D!vs&2If?Q?D!vs+2I!vs/E!#?]$!,_b,fD!#@Y9D!#@Y1!/cu%S?F!sM3!#@\&S?G!sA3LO2S?HQ2PO3S?I!#C?0`!#@_%!/dM5S?JO2S?KO2S?LO2f2Q9CQ?FQ?Lf1!s1$GQ?Kf0!s1$IQ?J!#9]%!#D7%!#A~$1=!t7%f0!/Ee$!#74$UQ?Hf<Q2L!v=$oQ2SQ2LQ2X!#Ay%6!tq%f>f1g04Jjf1Q2XQ2XQ4jf0O5O2i3@2Hk!ss$@pB012!'s>%O4i3A2Q!#7b$Ai3B3Q1!s3%Bi3C3Q1!&F6$CO4!#B:$!#8-&!s2%i3D4__rc!s4$D!t+$?i3E4Hinv!s4$E!&P=$n211100001012!#Pu%!tT$@i3F4Hfr!#Ph$F!sTEG3H!47z$3G!sSC!#Gb%!sL&0!sL-12Q000i3H1e!u0$Hi3I4Hsok!s4$Ii3J3Hfb!s3$Ji3K3Hv!s3%Ki3L5Hpins!s5$Li3M4Hsc!vA%Mi3N3Hs!v&%N!#lt@!$]}&6!#K<?:p+04!sN%!#K<G8!#ltJ9!#ltFei3O3P!$j^$3Oi3P3P18!s3$Pi3Q3P22!s3$Qi3R2P9!s2$Ri3S3P!$k?$3Si3T2P!sX%Ti3U3P!$jI$3Ui3V2P!sd%Vi3W6Fdist!#Q`$Wi3X5Flen!s5%X!y#EY6Fcodes!sV$Y!sVEZ5Fwor!{p%Z!sUE[5Fn!4J>%3[!sUE\4Ffl5!sT$\!sTE]5Fsane!sU$]!sUE^3Fin!sS$^!sSE_4Fbad!sT$_!sTE`5Fjta!w;%`!sUEa7Fm16224!sW$a!sWEb6Fnlen!wl%b!sVEc!xs$!sU%c!sUEd6F!-E;'3d!sVEe3Fs!#4O$e!sS?!#5?&2!sR$2w!s+$x!#3X'0!t,;f5Routp!t/$f!sUC!sL$6!sL+!u&<g3R!xl&g!sSC!sL$4!sLH0!sLH1!sLH5!sLH2!sLH3!sL?2!v/$h3G2!|y%hi3i3G1!+&v$i!wfEj3G2!#c^$j!w>Ek2G9!sR$k!sREl3G!{z&l!u6Em2G!sR%mi3n2G!#>$$n!u4Eo2G!#;H$o!zz?!sR%p2G!v4%p!u3Eq3G27!sS$q!sSEr2G!v`%r!u_Es6Mmap_WpB213si3t!s6%!${1$ti3u!s6%S!s6$ui3v!s6%Z!s6$vi3w!s6%f!s6$wi3x6Mleft!#<X$xi3y5Mou!s5&yi3z3Mfr!s3$zi3{3Mz!#=D${i3|4Mout!s4$|i3}4Minp!s4$}i3~4Mwin!s4$~i406M!#9L%2140i415M!#9+$2141i425M!#4M$2142i433M!#>6$43i444Mrod!s4$4i453CSb!s3$5i465Csp47!s5$6i473CP!v3$47i483CI!s3%8i493CI!v=$49i4:3CS!s@%:i4;3CS!s@%;i4<3CSI!s3$<i4=3CZ!sM%=i4>3CZO!s3$>i4?3CZ!sM%?i4@3CZ!w0$4@i4A3Cf!sZ%Ai4B3Cf!t%%Bi4C3Cf!sZ%Ci4D3Cf!sZ%!%$u$qi4E3Co!s`%Ei4F3Co!s`%Fi4G3Co!s`%Gi4H3Co!s`%Hi4I3Co!xC$4Ii4J7Cnofas!wU$4Ji4K6Chook!vs%!%%[$y!s+$z!s+$!%>A$!xF$2!sJ$2!18K$u!s+$~i4L4Cre!st%Li4M5HdofspB014Mi4N5HextD!s5$Ni4O2T!s2%O!|}D4P4!s`+P!sT7!#D{$!sT%!stEQ5Hl!tf'Q!sUER!u-$L!sU$Ri4S2T!s2%S!saET4!s`+T!u-eU2CI!sr$U!~zD4V3Hwb!sS$V!sSEW3Hw!v,%W!sSEX3Hwl!sS$X!sSC!s+$|!sLH}!tGEY5H!#C0&4Y!sU=i4Z3HB8!sM$Zi4[5Hl25!s5%[i4\3Hh6!s3$\i4]2HV!s2$]i4^3G13!s3$^i4_2HF!s2$_i4`2HM!s2$`i4a2R!wH%ai4b2H!zP%bi4c1!sI%cpB013!'y7$Bi4d1!s7$4di4e1!w#%eo").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma lf_call : forall s c r M R3,
    pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) -> is_mode s = LEN -> 6 <= ir_have r -> 258 <= ir_left r ->
    ir_bits r < 8 ->
    len_facts v s c -> LMEM v (mkW s c r) M -> RETC v (mkW s c r) M ->
    getr R3 1 = zw (addr! (AddrU.f_inflate + 0x1b34)) -> getr R3 2 = zw (cv_sp v - 256) -> getr R3 10 = zw (cv_ZP v) -> getr R3 11 = zw (ir_out r) ->
    let w1 := inflate_fast (RESTORE (mkW s c r)) in
    exists R4 M4,
      msteps s6u_segs (mkst R3 (Z_to_bv 64 AddrU.f_inflate_fast) (lf_tower v s r M) s6u_rom) (mkst R4 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1b34))) M4 s6u_rom)
      /\ getr R4 2 = zw (cv_sp v - 256)
      /\ (forall k : reg, In k if_kept -> getr R4 k = getr R3 k)
      /\ LMEM v (LOADl w1 (ir_left r)) M4 /\ RETC v (LOAD w1) M4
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
    assert (Hobc : cells s6u_segs M1 (cv_P0 v) 1 1 (arr_len ob) (arr_get ob)).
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
    unfold offimg, IMG6_TOP in CoZ, CoS, CoI, CoP, CoW.
    pose proof if6_RO as HRO.
    assert (CS8 : cv_S v mod 8 = 0).
    { clear - CS. destruct CS as (_ & _ & H16). apply Z.mod_divide in H16; [|lia]. destruct H16 as [k Hk]. rewrite Hk.
      replace (k * 16) with ((k * 2) * 8) by lia. apply Z.mod_mul. lia. }
    assert (PRE : iff_pre s6u_segs is6_LENFIX is6_DISTFIX ROD6_LO ROD6_HI IMG6_TOP M1 (cv_sp v - 416) (zw (addr! (AddrU.f_inflate + 0x1b34))) (iset_head sR (cv_hd v)) cM r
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
      all: try (unfold ROD6_LO, ROD6_HI, IMG6_TOP, is6_LENFIX, is6_DISTFIX in *;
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
    assert (Hmsg : cell s6u_segs M1 (cv_ZP v + 48) 8 (msg6_addr (ic_msg cM))) by (rewrite Fo11, <- K7; exact Z48).
    (* [comment removed for export] *)
    pose proof IFAST as IF. unfold inflate_fast_spec6, inflate_fast_spec_at in IF.
    assert (Hok' : ff_ok (iset_head sR (cv_hd v)) cM r = true) by (rewrite InflFfHead.ff_ok_head; exact Hok).
    destruct (IF M1 (cv_sp v - 416) (zw (addr! (AddrU.f_inflate + 0x1b34))) (iset_head sR (cv_hd v)) cM r (cv_ZP v) (cv_S v) (cv_I0 v) (cv_P0 v) (cv_WB v) R3 PRE Hmsg
                ltac:(clear - Rout Rlf0 PNO; lia) A1 ltac:(replace (cv_sp v - 416 + 160) with (cv_sp v - 256) by (clear; lia); exact A2) A10 A11 Hok')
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
    assert (TA : forall a (w : nat) x, cell s6u_segs M1 a w x -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
              (a + Z.of_nat w <= cv_sp v - 416 \/ cv_sp v - 256 <= a) ->
              (a + Z.of_nat w <= cv_P0 v \/ cv_P0 v + cv_NO v <= a) ->
              (a + Z.of_nat w <= cv_ZP v \/ cv_ZP v + 12 <= a) -> (a + Z.of_nat w <= cv_ZP v + 24 \/ cv_ZP v + 36 <= a) -> (a + Z.of_nat w <= cv_ZP v + 48 \/ cv_ZP v + 56 <= a) ->
              (a + Z.of_nat w <= cv_S v + 8 \/ cv_S v + 12 <= a) -> (a + Z.of_nat w <= cv_S v + 96 \/ cv_S v + 108 <= a) ->
              cell s6u_segs m' a w x).
    { clear - Pag. intros a w x Hc Ha Hw D1 D2 D3 D4 D5 D6 D7. apply (cell_agree_out s6u_segs _ M1 m' a w x Pag); [| exact Ha | exact Hw | exact Hc].
      intros y Hy. unfold FFall. cbn [in_franges]. lia. }
    assert (TAs : forall P st (w : nat) n f, cells s6u_segs M1 P st w n f -> Z.of_nat w <= st -> 0 <= P -> P + st * n <= 2 ^ 64 ->
              (P + st * n <= cv_sp v - 416 \/ cv_sp v - 256 <= P) ->
              (P + st * n <= cv_P0 v \/ cv_P0 v + cv_NO v <= P) ->
              (P + st * n <= cv_ZP v \/ cv_ZP v + 56 <= P) ->
              (P + st * n <= cv_S v + 8 \/ cv_S v + 108 <= P) ->
              cells s6u_segs m' P st w n f).
    { clear - Pag. intros P st w n f Hc Hwst HP HPn D1 D2 D3 D4. apply (cells_agree_out s6u_segs _ M1 m' P st w n f Pag); [| exact Hwst | exact HP | exact HPn | exact Hc].
      intros y Hy. unfold FFall. cbn [in_franges]. lia. }

    assert (EsR2 : is_lens sR = is_lens s /\ is_work sR = is_work s) by (subst sR; clear; destruct s; split; reflexivity).
    destruct EsR2 as [EsRl EsRw].
    pose proof (FFRAME sR cM r) as FR. cbv zeta in FR. rewrite <- Ew2 in FR. cbn [w_c] in FR. rewrite Fo3, Fo6 in FR.
    destruct FR as (FRle & FRlen & FRget). rewrite G3 in FRle, FRget.
    exists R4, m'.
    split; [unfold A6_INFLATE_FAST in Hms; exact Hms|].
    split; [replace (cv_sp v - 256) with (cv_sp v - 416 + 160) by (clear; lia); exact B2|].
    split; [exact Bkept|].
    split.
    { unfold LOADl. cbn [w_s w_c w_r]. constructor; cbn [w_s w_c w_r ir_put ir_out ir_left ir_ret].
      - intros x Hx. rewrite (Pag x); [exact (Mrod x Hx)|]. unfold FFall. cbn [in_franges]. unfold ROD6_LO, ROD6_HI in Hx.
        specialize (CoP HNO). clear - Hx Csp CoP CoZ CoS. lia.
      - rewrite is6_scalars_isl. unfold is6_LENFIX, is6_DISTFIX in Psc. exact Psc.
      - rewrite El1, <- EsRl. apply (TAs _ _ _ _ _ Mlens); [cbn; clear; lia | clear - CS; lia | clear - CS; lia | clear - CfS; lia | specialize (CSP HNO); clear - CSP; lia | clear - CZS; lia | clear; lia].
      - rewrite Ewk1, <- EsRw. apply (TAs _ _ _ _ _ Mwork); [cbn; clear; lia | clear - CS; lia | clear - CS; lia | clear - CfS; lia | specialize (CSP HNO); clear - CSP; lia | clear - CZS; lia | clear; lia].
      - rewrite Ecd1, <- Ecd. apply (TAs _ _ _ _ _ Mcodes); [cbn; clear; lia | clear - CS; lia | clear - CS; lia | clear - CfS; lia | specialize (CSP HNO); clear - CSP; lia | clear - CZS; lia | clear; lia].
      - intros HWN. rewrite Ewin1, <- Ewin. apply (TAs _ _ _ _ _ (Mwin HWN)); [cbn; clear; lia | clear - CWB; lia | clear - CWB; lia | clear - CfW HWN CWB; lia | specialize (CPW HNO); clear - CPW HWN CWB; lia | clear - CZW HWN CWB; lia | clear - CSW HWN CWB; lia].
      - rewrite Pin, <- K5. apply (TAs _ _ _ _ _ Minp); [cbn; clear; lia | clear - CI0; lia | clear - CI0; lia | specialize (CfI HNI); clear - CfI; lia | clear - CIP HNI; lia | clear - CZI HNI; lia | specialize (CSI HNI); clear - CSI; lia].
      - intros i Hi. rewrite <- (Hag2 i Hi). apply Pcells. clear - Hi Pnout. lia.
      - unfold izs6. rewrite Pti, Pto, Pad, Pdt, <- K8, <- K9, <- K10, <- K11.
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
        apply (TA _ _ _ Z88); clear - CZP CfZ CZO CZS HNO; cbn; lia.   (*        (data_type, 10-30) *)
      - unfold iframe6. unfold INF_FRAME.
        split.
        { intros rg o Hro. pose proof (Fsv rg o Hro) as X. cbn in Hro.
          assert (Ho : 152 <= o /\ o + 8 <= 256)
            by (clear -Hro; destruct Hro as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]]]]]; injection E as <- <-; lia). clear Hro.
          apply (TA _ _ _ X); specialize (CfP HNO); clear - Csp CfP CfZ CfS Ho; cbn; lia. }
        rewrite ?Z.add_0_r.
        repeat match goal with |- _ /\ _ => split end;
          (eapply TA; [eassumption | | | | | | | | |]; specialize (CfP HNO); clear - Csp CfP CfZ CfS; cbn; lia).
      - apply (TA _ _ _ Moutc); specialize (CfP HNO); clear - Csp CfP CfZ CfS; cbn; lia.
      - apply (TA _ _ _ Mleftc); specialize (CfP HNO); clear - Csp CfP CfZ CfS; cbn; lia.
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
  Definition ret_pins : list (Z * expr) := [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat)].

  (* [comment removed for export] *)
  Local Ltac ret_run mode_lit dirs rds R4 M4 r' R5 HR5 Hfr5 Hms5 :=
    arm_symexP (@nil (Z * expr)) ilS 30%nat dirs
      ([RVal (ELit 16209); RVal (EAdd (EVar 43%nat) (EVar 44%nat)); RVal (EVar 36%nat); RVal (EAdd (EVar 37%nat) (EVar 38%nat)); RVal (EVar 39%nat);
        RVal (ELit mode_lit); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 35%nat)] ++ rds)
      ret_pins (@nil (nat * Z)) v r' (@nil Z) NoVals F0
      (mkst R4 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1b34))) M4 s6u_rom) R5 HR5 Hfr5 Hms5.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma lf_ret : forall s1 c1 (r : iregs) R4 M4,
    let w1 := LOAD (mkW s1 c1 r) in
    LMEM v (LOADl (mkW s1 c1 r) (ir_left r)) M4 -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) w1 ->
    (is_mode s1 = LEN \/ is_mode s1 = TYPE \/ is_mode s1 = BAD) -> 0 <= is_bits s1 < 8 ->
    getr R4 2 = zw (cv_sp v - 256) -> getr R4 8 = zw (cv_S v) -> getr R4 18 = zw (cv_ZP v) ->
    getr R4 3 = getr (cv_R0 v) 3 -> getr R4 4 = getr (cv_R0 v) 4 ->
    let w' := if is_mode s1 =? TYPE then mkW (iset_back s1 (-1)) c1 (w_r w1) else w1 in
    let ML := wbytes M4 (zw (cv_sp v - 256 + 112)) (Z_to_le_bytes 8 (ic_avail_out c1)) in
    let M' := if is_mode s1 =? TYPE then wbytes ML (zw (cv_S v + 7164)) (Z_to_le_bytes 4 (-1)) else ML in
    exists R',
      msteps s6u_segs (mkst R4 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1b34))) M4 s6u_rom) (mkst R' (Z_to_bv 64 (arm6_pc (is_mode s1))) M' s6u_rom)
      /\ LFIX v R' /\ LVARS v w' R' /\ getr R' 27 = zw (-3)
      /\ LMEM v w' M'.
  Proof.
    intros s1 c1 r R4 M4. cbv zeta. intros HM HP Hmd Hb8 A2 A27 A8 A3 A4.
    open_ictx C. pose proof HP as HP0. open_pinv HP0. open_rinv RI. open_cinv CI.
    unfold LOAD, LOADl, wset_r in *. cbn [w_s w_c w_r ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in *.
    pose proof HM as HM0. open_lmem HM. open_frame Mfr. open_zs Mzs. unfold mapped in *.
    pose proof (is6_mode_h _ _ _ _ Msc) as C8. pose proof (is6_hold_h _ _ _ _ Msc) as C80. pose proof (is6_bits_h _ _ _ _ Msc) as C88.
    assert (Hput : 0 <= ic_next_out c1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    set (r' := mkIR (ic_next_in c1) (ic_avail_in c1) (ic_next_out c1) (ic_avail_out c1) (is_hold s1) (is_bits s1) (ir_in r) (ir_out r) (ir_ret r)) in *.
    set (rl := mkIR (ic_next_in c1) (ic_avail_in c1) (ic_next_out c1) (ir_left r) (is_hold s1) (is_bits s1) (ir_in r) (ir_out r) (ir_ret r)) in *.
    change (ic_next_in c1) with (ir_next r') in Z0. rewrite Z.add_0_r in Z0. change (ic_avail_in c1) with (ir_have r') in Z8.
    change (ic_next_out c1) with (ir_put r') in Z24. change (ic_avail_out c1) with (ir_left r') in Z32.
    change (is_hold s1) with (ir_hold r') in C80. change (is_bits s1) with (ir_bits r') in C88.
    change (ir_out r) with (ir_out r') in Moutc.
    assert (B36 : 0 <= ir_have r' < 2 ^ 31) by (subst r'; cbn; clear - Rhv0 Rnh Rnx0 CI0; lia).
    assert (B38 : 0 <= ir_put r' < 2 ^ 31) by (subst r'; cbn; clear - Rpt0 Rpl Rlf0 CP0; lia).
    assert (B39 : 0 <= ir_left r' < 2 ^ 31) by (subst r'; cbn; clear - Rpt0 Rpl Rlf0 CP0; lia).
    assert (B40 : 0 <= ir_hold r' < 2 ^ 64) by (subst r'; cbn; clear - Rhold64; exact Rhold64).
    assert (B41 : 0 <= ir_bits r' < 64) by (subst r'; cbn; clear - Hb8; lia).
    assert (B42 : 0 <= ir_out r' < 2 ^ 31) by (subst r'; cbn; clear - Rout Rlf0 CP0; lia).
    assert (B44 : 0 <= ir_next r' < 2 ^ 31) by (subst r'; cbn; clear - Rnx0 Rnh Rhv0 CI0; lia).
    (* [comment removed for export] *)
    assert (HML : LMEM v (mkW s1 c1 r') (wbytes M4 (zw (cv_sp v - 256 + 112)) (Z_to_le_bytes 8 (ir_left r')))).
    { apply (LMEM_store_leftc v C s1 c1 rl r' M4 HM0); [exact Hput | reflexivity | clear - B39; subst r'; cbn in *; lia | reflexivity]. }
    destruct Hmd as [Hm|[Hm|Hm]]; rewrite Hm in C8 |- *.
    2:{ (* [comment removed for export] *)
      change (TYPE =? TYPE) with true. cbv iota.
      ret_run 16191 [true] [RVal (EAdd (EVar 33%nat) (ELit 7160))] R4 M4 r' R5 HR5 Hfr5 Hms5.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFTR1" G end.
      set (ML := wbytes M4 (zw (cv_sp v - 256 + 112)) (Z_to_le_bytes 8 (ir_left r'))) in *.
      set (M5 := wbytes ML (zw (cv_S v + 7164)) (Z_to_le_bytes 4 (-1))) in *.
      assert (HM5 : LMEM v (mkW (iset_back s1 (-1)) c1 r') M5).
      { apply (LMEM_store_scalar v C s1 c1 r' _ ML 7164 _ HML); [clear; lia | cbn; clear; lia | exact Hput | | | | | ]; try (destruct s1; reflexivity).
        apply (is6_upd_back_h ML (cv_S v) _ s1 (-1) (lm_sc _ _ _ HML)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      symex_reg HR5 (26%bv : reg) as Q25. symex_reg HR5 (23%bv : reg) as Q24. symex_reg HR5 (9%bv : reg) as Q9.
      symex_reg HR5 (25%bv : reg) as Q22. symex_reg HR5 (19%bv : reg) as Q18. symex_reg HR5 (1%bv : reg) as Q1.
      symex_reg HR5 (13%bv : reg) as Q13. symex_reg HR5 (11%bv : reg) as Q11.
      assert (Q2 : getr R5 2 = zw (cv_sp v - 256)) by (rewrite (Hfr5 (2%bv : reg) eq_refl); exact A2).
      assert (Q27 : getr R5 8 = zw (cv_S v)) by (rewrite (Hfr5 (8%bv : reg) eq_refl); exact A27).
      assert (Q8 : getr R5 18 = zw (cv_ZP v)) by (rewrite (Hfr5 (18%bv : reg) eq_refl); exact A8).
      assert (Q3 : getr R5 3 = getr (cv_R0 v) 3) by (rewrite (Hfr5 (3%bv : reg) eq_refl); exact A3).
      assert (Q4 : getr R5 4 = getr (cv_R0 v) 4) by (rewrite (Hfr5 (4%bv : reg) eq_refl); exact A4).
      clear Hfr5 HR5.
      destruct (disp6u v (iset_back s1 (-1)) c1 r' R5 M5 C HM5 Q2 Q27 ltac:(replace (is_mode (iset_back s1 (-1))) with TYPE by (rewrite <- Hm; destruct s1; reflexivity); cbv [HEAD TYPE]; lia))
        as (R' & Hms & G26 & Hfr).
      replace (is_mode (iset_back s1 (-1))) with TYPE in Hms by (rewrite <- Hm; destruct s1; reflexivity).
      exists R'. split; [eapply msteps_trans; [subst M5 ML; by_run Hms5 | subst M5 ML; by_run Hms]|].
      split; [unfold LFIX, INF_FRAME; regs_via Hfr|].
      split; [unfold LVARS; cbn [w_r]; regs_via Hfr|].
      split; [exact G26|].
      exact HM5. }
    - (* [comment removed for export] *)
      change (LEN =? TYPE) with false. cbv iota.
      ret_run 16200 [false] (@nil (option expr)) R4 M4 r' R5 HR5 Hfr5 Hms5.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFTR3" G end.
      set (ML := wbytes M4 (zw (cv_sp v - 256 + 112)) (Z_to_le_bytes 8 (ir_left r'))) in *.
      symex_reg HR5 (26%bv : reg) as Q25. symex_reg HR5 (23%bv : reg) as Q24. symex_reg HR5 (9%bv : reg) as Q9.
      symex_reg HR5 (25%bv : reg) as Q22. symex_reg HR5 (19%bv : reg) as Q18. symex_reg HR5 (1%bv : reg) as Q1.
      symex_reg HR5 (13%bv : reg) as Q13. symex_reg HR5 (11%bv : reg) as Q11.
      assert (Q2 : getr R5 2 = zw (cv_sp v - 256)) by (rewrite (Hfr5 (2%bv : reg) eq_refl); exact A2).
      assert (Q27 : getr R5 8 = zw (cv_S v)) by (rewrite (Hfr5 (8%bv : reg) eq_refl); exact A27).
      assert (Q8 : getr R5 18 = zw (cv_ZP v)) by (rewrite (Hfr5 (18%bv : reg) eq_refl); exact A8).
      assert (Q3 : getr R5 3 = getr (cv_R0 v) 3) by (rewrite (Hfr5 (3%bv : reg) eq_refl); exact A3).
      assert (Q4 : getr R5 4 = getr (cv_R0 v) 4) by (rewrite (Hfr5 (4%bv : reg) eq_refl); exact A4).
      clear Hfr5 HR5.
      destruct (disp6u v s1 c1 r' R5 ML C HML Q2 Q27 ltac:(rewrite Hm; cbv [HEAD LEN BAD]; lia)) as (R' & Hms & G26 & Hfr).
      rewrite Hm in Hms.
      exists R'. split; [eapply msteps_trans; [subst ML; by_run Hms5 | subst ML; by_run Hms]|].
      split; [unfold LFIX, INF_FRAME; regs_via Hfr|].
      split; [unfold LVARS; cbn [w_r]; regs_via Hfr|].
      split; [exact G26|].
      exact HML.
    - (* [comment removed for export] *)
      change (BAD =? TYPE) with false. cbv iota.
      ret_run 16209 [false] (@nil (option expr)) R4 M4 r' R5 HR5 Hfr5 Hms5.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFTR5" G end.
      set (ML := wbytes M4 (zw (cv_sp v - 256 + 112)) (Z_to_le_bytes 8 (ir_left r'))) in *.
      symex_reg HR5 (26%bv : reg) as Q25. symex_reg HR5 (23%bv : reg) as Q24. symex_reg HR5 (9%bv : reg) as Q9.
      symex_reg HR5 (25%bv : reg) as Q22. symex_reg HR5 (19%bv : reg) as Q18. symex_reg HR5 (1%bv : reg) as Q1.
      symex_reg HR5 (13%bv : reg) as Q13. symex_reg HR5 (11%bv : reg) as Q11.
      assert (Q2 : getr R5 2 = zw (cv_sp v - 256)) by (rewrite (Hfr5 (2%bv : reg) eq_refl); exact A2).
      assert (Q27 : getr R5 8 = zw (cv_S v)) by (rewrite (Hfr5 (8%bv : reg) eq_refl); exact A27).
      assert (Q8 : getr R5 18 = zw (cv_ZP v)) by (rewrite (Hfr5 (18%bv : reg) eq_refl); exact A8).
      assert (Q3 : getr R5 3 = getr (cv_R0 v) 3) by (rewrite (Hfr5 (3%bv : reg) eq_refl); exact A3).
      assert (Q4 : getr R5 4 = getr (cv_R0 v) 4) by (rewrite (Hfr5 (4%bv : reg) eq_refl); exact A4).
      clear Hfr5 HR5.
      destruct (disp6u v s1 c1 r' R5 ML C HML Q2 Q27 ltac:(rewrite Hm; cbv [HEAD LEN BAD]; lia)) as (R' & Hms & G26 & Hfr).
      rewrite Hm in Hms.
      exists R'. split; [eapply msteps_trans; [subst ML; by_run Hms5 | subst ML; by_run Hms]|].
      split; [unfold LFIX, INF_FRAME; regs_via Hfr|].
      split; [unfold LVARS; cbn [w_r]; regs_via Hfr|].
      split; [exact G26|].
      exact HML.
  Qed.

  (* [comment removed for export] *)
  Local Ltac bk3 s1 Hmd :=
    unfold bk_ok; clear - Hmd; destruct s1; cbn in Hmd |- *; split; intros EQ; exfalso;
    destruct Hmd as [E|[E|E]]; rewrite E in EQ; discriminate.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma lenF_core : forall s c r R M,
    pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) -> is_mode s = LEN -> len_facts v s c ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIXc v R -> getr R 13 = zw (cv_ZP v) -> LVARS v (mkW s c r) R ->
    6 <= ir_have r -> 258 <= ir_left r -> ir_bits r < 8 ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1af0))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (arm_LEN ivar_16 (mkW s c r)) R' M' pc'.
  Proof.
    intros s c r R M HP Hmode HD HM HRC HX HF G13 HV Hh6 Hl258 HB8.
    rewrite (arm_LEN_fast s c r Hh6 Hl258 HB8). cbv zeta.
    pose proof HP as HP0. open_pinv HP0.
    open_ictx C. open_lx HX. pose proof HF as HF0. open_fixc HF0.
    destruct (lf_pre s c r R M HD RI HM HF G13 HV Hh6 Hl258 HB8) as (R1 & Hms1 & A10 & A11 & A1 & A2 & Hfr1).
    destruct (lf_call s c r M R1 HP Hmode Hh6 Hl258 HB8 HD HM HRC A1 A2 A10 A11)
      as (R4 & M4 & Hms2 & B2 & Bkept & HM4 & HRC4 & HF4 & Er & Hmd & Hb8 & Hhold & HP4 & (Hsb & Ewr & Ewb & Efl & Ehd & Hmsg)).
    remember (inflate_fast (RESTORE (mkW s c r))) as w1 eqn:Ew1. destruct w1 as [s1 c1 r1]. cbn [w_s w_c w_r] in *. subst r1.
    assert (KR : forall k : reg, In k if_kept -> reg_in k [1; 10; 11; 12]%bv = false -> getr R4 k = getr R k)
      by (intros k Hk Hk'; rewrite (Bkept k Hk); exact (Hfr1 k Hk')).
    (* [comment removed for export] *)
    destruct (lf_ret s1 c1 r R4 M4 HM4 HP4 Hmd Hb8 B2
                ltac:(rewrite (KR (8%bv : reg)); [exact G27 | cbn; clear; tauto | reflexivity])
                ltac:(rewrite (KR (18%bv : reg)); [exact G8 | cbn; clear; tauto | reflexivity])
                ltac:(rewrite (KR (3%bv : reg)); [exact G3 | cbn; clear; tauto | reflexivity])
                ltac:(rewrite (KR (4%bv : reg)); [exact G4 | cbn; clear; tauto | reflexivity]))
      as (R' & Hms3 & HF' & HV' & G26' & HM').
    unfold LOAD, LOADl, wset_r in HV', HM', HRC4, HF4, HP4 |- *. cbn [w_s w_c w_r ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in HV', HM', HRC4, HF4, HP4 |- *.
    assert (Hmsg' : -1 <= ic_msg c1 <= 27).
    { destruct Hmsg as [E | [E|[E|[E|E]]]]; [rewrite E; exact Xmsg | discriminate E | injection E as E | injection E as E | injection E as E];
        rewrite E; cbv; split; discriminate. }
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (Hlive : live_mode (is_mode s1)) by (destruct Hmd as [E|[E|E]]; rewrite E; live_mode_tac).
    destruct Hsb as (S1 & S2 & S3).
    unfold RETC in HRC4 |- *. cbn [w_r ir_ret] in HRC4 |- *.
    assert (HRCL : cell s6u_segs (wbytes M4 (zw (cv_sp v - 256 + 112)) (Z_to_le_bytes 8 (ic_avail_out c1))) (cv_sp v - INF_FRAME + 64) 8 (ir_ret r)).
    { apply (cell_write_other _ _ _ _ _ _ _ HRC4); rewrite ?length_Z_to_le_bytes; cbn; unfold INF_FRAME in *; clear - Csp; lia. }
    destruct (is_mode s1 =? TYPE) eqn:ET.
    - (* [comment removed for export] *)
      exists R', (wbytes (wbytes M4 (zw (cv_sp v - 256 + 112)) (Z_to_le_bytes 8 (ic_avail_out c1))) (zw (cv_S v + 7164)) (Z_to_le_bytes 4 (-1))), (arm6_pc (is_mode s1)).
      split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
      cbn [arm_post w_s w_r ir_put]. replace (is_mode (iset_back s1 (-1))) with (is_mode s1) by (destruct s1; reflexivity).
      split; [reflexivity|]. split; [| split].
      + split; [exact HM'|]. split; [| split].
        * cbn [w_r ir_ret]. apply (cell_write_other _ _ _ _ _ _ _ HRCL); rewrite ?length_Z_to_le_bytes; cbn; unfold sep, INF_FRAME, INF_SCRATCH in *; clear - Csp CS CfS; lia.
        * apply (LX_step0 v s c r _ c1 _ HX NH NB); cbn [ir_in ir_ret];
            [ destruct s1; exact Ewr | destruct s1; exact Ewb | destruct s1; exact Efl
            | replace (is_mode (iset_back s1 (-1))) with (is_mode s1) by (destruct s1; reflexivity); exact Hlive
            | replace (is_mode (iset_back s1 (-1))) with (is_mode s1) by (destruct s1; reflexivity);   (* E12 (      ): fl_guard *)
              destruct Hmd as [E|[E|E]]; rewrite E; reflexivity
            | reflexivity | exact Xret | exact Hmsg' | destruct s1; exact Ehd | bk3 s1 Hmd ].
        * split; [exact HF'|]. split; [exact HV'|]. intros _; exact G26'.
      + unfold same_blocks in *. destruct s1; cbn in S1, S2, S3 |- *. split; [exact S1 | split; [exact S2 | exact S3]].
      + apply (MFRAME_store v (ir_put r) (ic_next_out c1) (ic_next_out c1)); [| clear; lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r) (ic_next_out c1) (ic_next_out c1) M M4); [exact HF4 | clear; lia | clear - Csp; lia | clear - Csp; cbn; lia | left; unfold INF_FRAME, INF_SCRATCH; clear; cbn; lia].
    - (* [comment removed for export] *)
      exists R', (wbytes M4 (zw (cv_sp v - 256 + 112)) (Z_to_le_bytes 8 (ic_avail_out c1))), (arm6_pc (is_mode s1)).
      split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
      cbn [arm_post w_s w_r ir_put].
      split; [reflexivity|]. split; [| split].
      + split; [exact HM'|]. split; [| split].
        * cbn [w_r ir_ret]. exact HRCL.
        * apply (LX_step0 v s c r _ c1 _ HX NH NB); cbn [ir_in ir_ret];
            [ exact Ewr | exact Ewb | exact Efl | exact Hlive
            | destruct Hmd as [E|[E|E]]; rewrite E; reflexivity   (* E12 (      ): fl_guard *)
            | reflexivity | exact Xret | exact Hmsg' | exact Ehd | bk3 s1 Hmd ].
        * split; [exact HF'|]. split; [exact HV'|]. intros _; exact G26'.
      + exact (conj S1 (conj S2 S3)).
      + apply (MFRAME_store v (ir_put r) (ic_next_out c1) (ic_next_out c1) M M4); [exact HF4 | clear; lia | clear - Csp; lia | clear - Csp; cbn; lia | left; unfold INF_FRAME, INF_SCRATCH; clear; cbn; lia].
  Qed.
End LenFast.
End FXG.
