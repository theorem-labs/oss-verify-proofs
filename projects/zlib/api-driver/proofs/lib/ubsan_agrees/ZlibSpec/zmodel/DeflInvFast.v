(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateInvKeep OverlayFBS DeflRoom.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import LmatchModel FillWinModel SendModel DeflFastModel TreesTab.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import RefFlushBlk11 RefFlushPend1 RefDeflFastOk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import DeflInvTally DeflInvBits DeflInvTfb DeflInvLm DeflInvStep DeflInvFbo DeflInvFw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflInvFast () := KReplay.lz_vm "#%%bI47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00K!tM?2!sD=8positive01!sKG3!t6@!si-4Init9Datatypes4bool01C56Stdlib6ZArith6BinInt1Z2leC!vAs<ds_lookahead!tH<3add!tIt;ds_strstart!t't=MIN_LOOKAHEAD!uO=mul!xAG2!tot9ds_w_sizeI!x~15Logic2or00!u,=sub!s]83and00!t{t8ds_level!t$g:!t$&Inv8lz_stratC;!s~e;DeflInvFast4FAST3lzmI!u#q5drunR!w$i=RefDeflFastOk5p1_ok!u~x6LZPOST!u&h!u#'Model7p1_spec!w'r6dpostR00!|$9eq!{Hv:ds_pending!t&t>!t&,_out!vLr4dcfg!#<'h!{O0invR!s}vcall!x-v<ds_hash_size!x0xlit_buf!t-x9ds_status!{?uBUSY_STATE!t&t7ds_wrapC!#:%7no!#=mt<cs_avail_out!uFxstrm!#;+q:dcfg!zW$sK!#5$:1!yjuMIN_MATCH!t%g!#9K-8dinv_lzw!#FH<list01I4!#@N%9micromega:ZM!s1';!#@c$!t_$!#8:3!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!#Ky-!u'81!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!w-8!sx-=!sx0C!xo<4find!#:ef!#A203lzw!#Hp=8leb!#AR$!u[;8BoolSpec!sl>2lt!#Iz<leb!v`=pro!#J#i9!#3[%Lz=insert_stringK!tJA!#5#t3NILC!tC<andb!sD=negb!vh=eqb!t|g6ZIface6wrap32!#H=t6lm_pre!xCrlongest_match!vB=pow!uHh!#Lc/;dispatch_ok!yFt@se!uL&_length!#FJnBlk8loop_out!#Oui!xZ0=!v8+spec!#=XnStepBdinv_!~,0!t1g>!#A&+Keep5kproj!xFt8set_head!t$yprev!#Bktset_ins_h!u'uds!t$z7ds!v+y7ds!x/y;ds_bi_vali!t'u9!t'%buf!#W>9x!#<_mInvLm9chain_inv!~_ucfg!~_2!#<':3fs!#N%g!#;e%3arr!#P?76eq_ind!sB88!sB%_r!#4Uu;kp!#hVo!t,'SettersA!t&'_!#4fn!t3@!}kk!t32B!t30!#3zk!wU2<kp!#nP,!u<v!t'+!wW~!t43!wXzC!t41!#8Ux?ds!#A}/!xbv?kp!t1|!vI&E!t-/!xh~!t76!xkzF!t74!xny>!xn+!#5ys!xm&>!xm+!#7'zD!t,-!xk~!t65!xjzE!t63!#74z9kp!#zE%!u<v?!t$%!wW~!t10!wRz@!t1-!wM{8kp!#|ol!u62>!t#$!wK~!t0/!wJz?!t0,!#5[x!$-'%ategy!xNv!#EZ%!t,t!v=&A!t&'!xT~!t32!#EZ}!t3,!#;7|prev!#@~|>kp!t0{!#:#&!t,-!#;7~!t64!#;7z!t63!#6hz7!}@%m!$?3s5cstrm!#Uyh!v;2=strm!xT~!t/-!xMz>!t/+!xF$K!$7uyf!#nUh!~+7!$1V+!t0v<kp!$-\p!u86!$-^q!t029!|e$!$-`j!}j6wrap!#8XsAds_max_lazy!#p/%!u4uAkp!t3v!#:p3block!#O%~!t0s!u80B!#Q;'availabl!zdwB!#Q?'!t4+I!#49{0!$C3w8drun_lzf!v=g!$43,9di_fastp!$I:r7!t#&!s}r5dc_ai!zFt;!$97'in!$,J'4Bool!s'$=andb_true_iff!$TXA2!sg7neg!sg,!#|};7eqb_neq!sG<6leb_le!#jk75proj!#;Og!#lA%7arr_ge!$-&<6modulo!tAn9!$&C$_i!$Vs<>pow_pos_nonneg!#qk74True!$0O=:pow!sf&!$:KA2K!$:KL2!$6SC5Psatz06!sOK2!tl<3nat!sEC1!t5K4!$9#=3Pol!$]v>1Z03!t6K5!sOK7!w<N1!$>A?3!sD@2!$>AE8!sJF5!sJF3!$=+D2!$=+H5!xe<6option!uNH7!t;I!$?3E!uPF5!sIE4!sIE7!zE>N02!~i85False!#N^h!#=+-6lm_run!w/F6!#:Ls?s!$4q'!#Bu$!$cN<ax!tLt9MAX!$J`%!tF=in!w7oStepDdinv_!upK8min!$5z$!sH=ax!$6DwD!$O>$!tw2!t3rE!v+2!#Y9$K!#;S<1!#>r79!|+$_ind!tou!u|1!#^Q%!#GBv9lzf_trans!#?pm>Z_HUFFMAN_ONLY!t$n5Z_RLE!v$x<!$>]'run!x{83and01!#Kixzf!#o3%!t+w;zf!#jio!$c[0_sl!xPn:Z_NO_FLUSH!#bNf!$Hd+;!#T:'te00K!t&}!y8y6NMPROG!#L+<2!tEx>dinv_fz_weaken!#42x!t2$hb!|j{lzf_refl".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma dinv_lzw : forall rm hb fz s, 0 <= rm -> dcfg s -> dinvR rm hb fz s -> lzw s.
Proof.
  intros rm hb fz s Hrm C I.
  pose proof (dcfg_sizes s C) as (Sw & Sh & Sl & Shl).
  pose proof (cf_table _ C) as TB. unfold cfg_ok, cfg_okt in TB.
  assert (LZ : 0 <= ds_max_lazy_match s <= 258) by lia.
  constructor.
  - symmetry. exact (cf_bl _ C).
  - exact (cf_symend _ C).
  - pose proof (di_room _ _ _ _ I). destruct (di_syms _ _ _ _ I) as (syms & D & _). pose proof (sy_next _ _ D). lia.
  - exact (cf_wmask _ C).
  - exact (cf_hmask _ C).
  - rewrite (cf_hshift _ C). pose proof (cf_hbits _ C). unfold MIN_MATCH. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
  - exact (di_ih _ _ _ _ I).
  - exact (di_str _ _ _ _ I).
  - exact (di_look _ _ _ _ I).
  - rewrite (cf_wl _ C). exact (di_sl _ _ _ _ I).
  - pose proof (di_ml _ _ _ _ I). unfold MAX_MATCH in *. lia.
  - exact (di_ms _ _ _ _ I).
  - lia.
  - intros i Hi. exact (ct_win _ (di_cty _ _ _ _ I) i Hi).
  - intros i Hi. exact (ct_head _ (di_cty _ _ _ _ I) i Hi).
  - intros i Hi. exact (ct_prev _ (di_cty _ _ _ _ I) i Hi).
Qed.

(* [comment removed for export] *)
Lemma dcfg_params : forall s, dcfg s -> ds_level s <> 0 ->
  1 <= ds_max_chain_length s <= 4096 /\ 0 <= ds_max_lazy_match s <= 258 /\ 0 <= ds_good_match s <= 258 /\ 0 <= ds_nice_match s <= 258.
Proof.
  intros s C Lz. pose proof (cf_table _ C) as TB. unfold cfg_ok, cfg_okt in TB. specialize (proj2 (proj2 (proj2 (proj2 TB))) Lz). lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma lm_run : forall rm hb fz s hh Ins,
  dcfg s -> dinvR rm hb fz s -> ds_level s <> 0 ->
  Ins hh -> hh <> 0 -> chain_inv Ins (ds_strstart s) (ds_w_size s) (ds_prev s) ->
  ds_strstart s - hh <= ds_w_size s - MIN_LOOKAHEAD -> 0 <= hh < 65536 ->
  ds_strstart s + MIN_LOOKAHEAD <= 2 * ds_w_size s -> 0 <= ds_prev_length s ->
  lm_pre s hh
  /\ let '(s', ml) := longest_match s hh in
     exists v, s' = set_match_start s v /\ 0 <= v < 2 ^ 32
       /\ ml <= ds_lookahead s /\ ml <= Z.max (ds_prev_length s) MAX_MATCH /\ Z.min (ds_prev_length s) (ds_lookahead s) <= ml
       /\ ((v = ds_match_start s /\ ml <= ds_prev_length s)
           \/ (0 <= v < ds_strstart s /\ ds_strstart s - (ds_w_size s - MIN_LOOKAHEAD) <= v)).
Proof.
  intros rm hb fz s hh Ins C I Lz Ihh Hnz HC Hdist Hhh Hstr Hpl1.
  pose proof (dcfg_sizes s C) as (Sw & Sh & Sl & Shl). pose proof (dcfg_params s C Lz) as (P1 & P2 & P3 & P4).
  assert (CTX : lm_ctx Ins s hh).
  { constructor; try assumption.
    - exact (cf_wmask _ C).
    - exists (ds_w_bits s). pose proof (cf_wbits _ C). split; [lia | exact (cf_wsize _ C)].
    - unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH. lia. }
  split.
  - apply (lm_pre_intro Ins s hh CTX); try lia.
    + exact (di_str _ _ _ _ I).
    + rewrite (cf_wl _ C). unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in Hstr. lia.
    + rewrite (cf_wl _ C). lia.
    + rewrite (cf_wmask _ C), (cf_pl _ C). lia.
    + rewrite (cf_pl _ C). lia.
    + pose proof (di_pl _ _ _ _ I). unfold MAX_MATCH in *. lia.
    + pose proof (di_look _ _ _ _ I). pose proof (di_sl _ _ _ _ I). pose proof (di_str _ _ _ _ I). lia.
  - pose proof (longest_match_post Ins s hh CTX) as LP.
    destruct (longest_match s hh) as [s' ml]. destruct LP as (v & Es & M1 & M2 & M3 & Alt).
    exists v. split; [exact Es|]. split.
    { pose proof (di_sl _ _ _ _ I). pose proof (di_look _ _ _ _ I). destruct Alt as [[-> _] | (A & B)]; [exact (di_ms _ _ _ _ I) | lia]. }
    split; [exact M1|]. split; [exact M3|]. split; [| exact Alt]. apply M2. exact (di_look _ _ _ _ I).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition fast_disp (s : deflate_state) : deflate_state * bool :=
  if Z.leb MIN_MATCH (ds_match_length s) then
    let '(s, bflush) := tr_tally_dist s (wrap32 (ds_strstart s - ds_match_start s)) (ds_match_length s - MIN_MATCH) in
    let s := set_lookahead s (ds_lookahead s - ds_match_length s) in
    let s :=
      if Z.leb (ds_match_length s) (ds_max_lazy_match s) && Z.leb MIN_MATCH (ds_lookahead s)
      then
        let s := set_match_length s (ds_match_length s - 1) in
        let s := deflate_fast_insert (Z.to_nat (ds_match_length s)) s in
        set_strstart s (ds_strstart s + 1)
      else
        let s := set_strstart s (ds_strstart s + ds_match_length s) in
        let s := set_match_length s 0 in
        let s := set_ins_h s (arr_get (ds_window s) (ds_strstart s)) in
        set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (ds_strstart s + 1)))
    in (s, bflush)
  else
    let '(s, bflush) := tr_tally_lit s (arr_get (ds_window s) (ds_strstart s)) in
    let s := set_lookahead s (ds_lookahead s - 1) in
    let s := set_strstart s (ds_strstart s + 1) in
    (s, bflush).

Lemma dispatch_spec_eq' : forall s, dispatch_spec s = (let '(s', b) := fast_disp s in after_tally s' b).
Proof. intros s. reflexivity. Qed.

Section FAST.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis TS : tfb_safe_stmt.
  Hypothesis TR : tfb_room_stmt.
  Hypothesis HPBL : 512 <= PBL.

  Let DRUN rm hb fz := drunR rm hb fz ws hs PBL ILEN OCAP tot0.
  Let DPOST := dpost ws hs PBL ILEN OCAP tot0.

  (* [comment removed for export] *)
  Lemma drun_relift : forall rm hb fz rm' hb' fz' s s',
    DRUN rm hb fz s -> dinvR rm' hb' fz' s' -> dcfg s' ->
    ds_strm s' = ds_strm s -> ds_pending s' = ds_pending s -> ds_pending_out s' = ds_pending_out s ->
    ds_w_size s' = ds_w_size s -> ds_hash_size s' = ds_hash_size s -> ds_lit_bufsize s' = ds_lit_bufsize s ->
    ds_status s' = ds_status s -> ds_wrap s' = ds_wrap s -> ds_level s' = ds_level s ->
    DRUN rm' hb' fz' s'.
  Proof.
    intros rm hb fz rm' hb' fz' s s' [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0] I' C' E1 E2 E3 E4 E5 E6 E7 E8 E9.
    split; [| rewrite E2; exact P0 | rewrite E3; exact PO0].
    constructor; rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9; try assumption.
    destruct CL; constructor; rewrite ?E1, ?E8; assumption.
  Qed.

  (* [comment removed for export] *)
  Record lzf (s s' : deflate_state) : Prop := MkLZF {
    zf_strm : ds_strm s' = ds_strm s; zf_pending : ds_pending s' = ds_pending s; zf_pout : ds_pending_out s' = ds_pending_out s;
    zf_ws : ds_w_size s' = ds_w_size s; zf_hs : ds_hash_size s' = ds_hash_size s; zf_lbs : ds_lit_bufsize s' = ds_lit_bufsize s;
    zf_status : ds_status s' = ds_status s; zf_wrap : ds_wrap s' = ds_wrap s; zf_level : ds_level s' = ds_level s;
    zf_strategy : ds_strategy s' = ds_strategy s; zf_bi_valid : ds_bi_valid s' = ds_bi_valid s; zf_bi_buf : ds_bi_buf s' = ds_bi_buf s;
    zf_lazy : ds_max_lazy_match s' = ds_max_lazy_match s; zf_bs : ds_block_start s' = ds_block_start s;
    zf_ma : ds_match_available s' = ds_match_available s }.
  Lemma lzf_refl : forall s, lzf s s. Proof. intros s; constructor; reflexivity. Qed.
  Lemma lzf_trans : forall a b c, lzf a b -> lzf b c -> lzf a c.
  Proof. intros a b c [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15] [B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13 B14 B15]; constructor; congruence. Qed.
  Lemma drun_lzf : forall rm hb fz rm' hb' fz' s s', DRUN rm hb fz s -> dinvR rm' hb' fz' s' -> dcfg s' -> lzf s s' -> DRUN rm' hb' fz' s'.
  Proof. intros rm hb fz rm' hb' fz' s s' D I C [F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15]. exact (drun_relift _ _ _ _ _ _ _ _ D I C F1 F2 F3 F4 F5 F6 F7 F8 F9). Qed.

  (* [comment removed for export] *)
  Lemma lit_run : forall hb fz s, 0 <= hb <= 1 -> DRUN 3 hb fz s -> 1 <= ds_lookahead s ->
    (lz_strat s -> 1 <= ds_level s <= 3 /\ ds_match_length s < MIN_MATCH) ->
    lit_ok ws PBL OCAP s
    /\ let '(s', bflush) := lit_core s in
       DRUN (if bflush then 0 else 3) 0 true s' /\ lzf s s'
       /\ ds_lookahead s' = ds_lookahead s - 1 /\ ds_strstart s' = ds_strstart s + 1
       /\ bflush = (ds_sym_next s' =? ds_sym_end s').
  Proof.
    intros hb fz s Hhb D Hlook Hfast. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    pose proof (dcfg_sizes s C) as (Sw & Sh & Sl & Shl).
    pose proof (di_str _ _ _ _ I) as Istr. pose proof (di_sl _ _ _ _ I) as Isl.
    assert (Hc : 0 <= arr_get (ds_window s) (ds_strstart s) < 256).
    { apply (ct_win _ (di_cty _ _ _ _ I)). rewrite (cf_wl _ C). lia. }
    pose proof (dinv_tally_lit _ _ s C I Slz P0 Sst (arr_get (ds_window s) (ds_strstart s)) Hc) as TL.
    pose proof (dcfg_tally_lit s (arr_get (ds_window s) (ds_strstart s)) C) as C1.
    unfold lit_ok, lit_core. cbv zeta.
    destruct (tr_tally_lit s (arr_get (ds_window s) (ds_strstart s))) as [s1 bflush]. cbn [fst snd] in *.
    destruct TL as (I1 & (syms & D0 & D1) & Hb & P1 & P2 & P3 & K1).
    (* [comment removed for export] *)
    assert (F : forall (f : deflate_state -> Z) kpf, (forall a b, kproj a = kproj b -> f a = f b) -> (forall x v, f (set_sym_next x v) = f x) -> kpf = f -> f s1 = f s).
    { intros f kpf E1 E2 _. rewrite (E1 _ _ K1), E2. reflexivity. }
    pose proof (F ds_strstart ds_strstart (fun a b H => kp_strstart b a H) strstart_set_sym_next eq_refl) as Fstr.
    pose proof (F ds_lookahead ds_lookahead (fun a b H => kp_lookahead b a H) lookahead_set_sym_next eq_refl) as Flook.
    pose proof (F ds_w_size ds_w_size (fun a b H => kp_w_size b a H) w_size_set_sym_next eq_refl) as Fws.
    pose proof (F ds_block_start ds_block_start (fun a b H => kp_block_start b a H) block_start_set_sym_next eq_refl) as Fbs.
    pose proof (F ds_level ds_level (fun a b H => kp_level b a H) level_set_sym_next eq_refl) as Flv.
    pose proof (F ds_match_length ds_match_length (fun a b H => kp_match_length b a H) match_length_set_sym_next eq_refl) as Fml.
    pose proof (F ds_match_start ds_match_start (fun a b H => kp_match_start b a H) match_start_set_sym_next eq_refl) as Fms.
    pose proof (F ds_match_available ds_match_available (fun a b H => kp_match_available b a H) match_available_set_sym_next eq_refl) as Fma.
    pose proof (F ds_strategy ds_strategy (fun a b H => kp_strategy b a H) strategy_set_sym_next eq_refl) as Fsg.
    pose proof (F ds_wrap ds_wrap (fun a b H => kp_wrap b a H) wrap_set_sym_next eq_refl) as Fwr.
    pose proof (F ds_hash_size ds_hash_size (fun a b H => kp_hash_size b a H) hash_size_set_sym_next eq_refl) as Fhs.
    pose proof (F ds_lit_bufsize ds_lit_bufsize (fun a b H => kp_lit_bufsize b a H) lit_bufsize_set_sym_next eq_refl) as Flb.
    pose proof (F ds_status ds_status (fun a b H => kp_status b a H) status_set_sym_next eq_refl) as Fst.
    pose proof (F ds_pending_out ds_pending_out (fun a b H => kp_pending_out b a H) pending_out_set_sym_next eq_refl) as Fpo.
    pose proof (F ds_max_lazy_match ds_max_lazy_match (fun a b H => kp_max_lazy_match b a H) max_lazy_match_set_sym_next eq_refl) as Flz.
    assert (Fsm : ds_strm s1 = ds_strm s) by (rewrite <- (kp_strm s1 (set_sym_next s (ds_sym_next s + 3)) (eq_sym K1)); dsr; reflexivity).
    (* [comment removed for export] *)
    assert (I2 : dinvR (if bflush then 0 else 3) hb true (set_lookahead s1 (ds_lookahead s1 - 1))).
    { apply dinv_set_lookahead.
      - destruct I1; constructor; try assumption.
        + intros _. rewrite Flv, Fml. unfold lz_strat. rewrite Fsg. intros A B. exact (proj2 (Hfast B)).
        + intros _. rewrite Flv. unfold lz_strat. rewrite Fsg. intros A B. pose proof (proj1 (Hfast B)) as X. clear -A X. lia.
      - rewrite Flook. clear -Hlook. lia.
      - rewrite Fstr, Flook, Fws. clear -Isl Hlook. lia.
      - rewrite Flv. unfold lz_strat. rewrite Fsg. intros _ A B. pose proof (proj1 (Hfast B)) as X. clear -A X. lia.
      - rewrite Fwr. intros W. destruct (di_negwrap _ _ _ _ I W) as [_ L0]. clear -L0 Hlook. lia.
      - rewrite Flv. intros L0. exfalso. exact (Slz L0).
      - clear. lia. }
    set (s2 := set_lookahead s1 (ds_lookahead s1 - 1)) in *.
    assert (I3 : dinvR (if bflush then 0 else 3) 0 true (set_strstart s2 (ds_strstart s2 + 1))).
    { apply (dinv_set_strstart _ hb); try exact I2; subst s2; dsr; rewrite ?Fstr, ?Flook, ?Fws, ?Flv, ?Fbs, ?Fma, ?Fms, ?Fsg; try lia.
      - intros L. exists (syms ++ [(0, arr_get (ds_window s) (ds_strstart s))]). split.
        + eapply dsyms_keep; [exact D1 | dsr; reflexivity ..].
        + rewrite zcovS_app1, (Z.eqb_refl 0). destruct (di_syms _ _ _ _ I) as (sy0 & Dy0 & COV0).
          rewrite (dsyms_unique _ _ _ Dy0 D0) in COV0. specialize (COV0 L). clear -COV0. lia.
      - unfold lz_strat. dsr. rewrite Fsg. intros _ A B. pose proof (proj1 (Hfast B)). lia. }
    remember (set_strstart s2 (ds_strstart s2 + 1)) as s3 eqn:Es3.
    replace (set_strstart s2 (ds_strstart s1 + 1)) with s3 by (subst s3 s2; dsr; reflexivity).
    assert (LF : lzf s s3).
    { subst s3 s2. constructor; dsr; try assumption. }
    assert (C3 : dcfg s3) by (subst s3 s2; apply dcfg_set_strstart, dcfg_set_lookahead; exact C1).
    assert (D3 : DRUN (if bflush then 0 else 3) 0 true s3) by exact (drun_lzf _ _ _ _ _ _ _ _ D I3 C3 LF).
    assert (E3a : ds_lookahead s3 = ds_lookahead s - 1) by (subst s3 s2; dsr; rewrite Flook; reflexivity).
    assert (E3b : ds_strstart s3 = ds_strstart s + 1) by (subst s3 s2; dsr; rewrite Fstr; reflexivity).
    assert (E3c : bflush = (ds_sym_next s3 =? ds_sym_end s3)) by (subst s3 s2; dsr; exact Hb).
    split.
    - split; [exact (dinv_lzw 3 hb fz s ltac:(lia) C I)|]. split; [exact (di_room _ _ _ _ I)|]. split; [exact Hlook|].
      split; [destruct bflush; [exact (dinv_lzw 0 0 true s3 ltac:(lia) C3 I3) | exact (dinv_lzw 3 0 true s3 ltac:(lia) C3 I3)]|].
      intros Hbf. rewrite Hbf in D3. exact (proj1 (fbo_run ws hs PBL ILEN OCAP tot0 TS TR HPBL 0 0 true s3 0 ltac:(lia) D3 ltac:(left; reflexivity))).
    - split; [exact D3|]. split; [exact LF|]. split; [exact E3a|]. split; [exact E3b|]. exact E3c.
  Qed.

  (* [comment removed for export] *)
  Lemma dinv_fz_true : forall rm hb fz s, dinvR rm hb fz s -> (1 <= ds_level s <= 3 -> lz_strat s -> ds_match_length s < MIN_MATCH) ->
    (4 <= ds_level s -> lz_strat s -> MIN_MATCH <= ds_match_length s ->
       1 <= ds_strstart s /\ 1 <= wrap32 (ds_strstart s - 1 - ds_match_start s) <= ds_w_size s - MIN_LOOKAHEAD /\ ds_match_length s <= ds_lookahead s + 1) ->
    dinvR rm hb true s.
  Proof. intros rm hb fz s I H H'. destruct I; constructor; try assumption; intros _; [exact H | exact H']. Qed.

  (* [comment removed for export] *)
  Lemma istep_run : forall rm s syms, 0 <= rm -> DRUN rm 1 false s -> 1 <= ds_match_length s -> MIN_MATCH <= ds_lookahead s ->
    ds_strstart s + 1 + ds_lookahead s <= 2 * ds_w_size s -> 1 <= ds_level s <= 3 -> lz_strat s ->
    dsyms syms s -> ds_strstart s + ds_match_length s - ds_block_start s <= zcovS syms + ds_match_available s ->
    lzw s
    /\ let s' := istep s in
       DRUN rm 1 false s' /\ lzf s s' /\ dsyms syms s'
       /\ ds_strstart s' = ds_strstart s + 1 /\ ds_match_length s' = ds_match_length s - 1 /\ ds_lookahead s' = ds_lookahead s.
  Proof.
    intros rm s syms Hrm D Hml Hlook Hsl Hlv Hst DS COV. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    split; [exact (dinv_lzw _ _ _ _ Hrm C I)|].
    unfold istep. cbv zeta.
    (* [comment removed for export] *)
    set (s1 := set_strstart s (ds_strstart s + 1)).
    assert (I1 : dinvR rm 0 false s1).
    { subst s1. apply (dinv_set_strstart rm 1 false 0 s); try exact I; try lia.
      intros _. exists syms. split; [exact DS | lia]. }
    assert (C1 : dcfg s1) by (subst s1; apply dcfg_set_strstart; exact C).
    (* [comment removed for export] *)
    pose proof (dinv_insert_string rm false s1 C1 I1 ltac:(subst s1; dsr; exact Hlook)) as INS.
    pose proof (dcfg_insert_string s1 (ds_strstart s1) C1) as C2.
    pose proof (insert_string_fields s1 (ds_strstart s1)) as IF.
    replace (ds_strstart s1) with (ds_strstart s + 1) in INS, C2, IF by (subst s1; dsr; reflexivity).
    destruct (insert_string s1 (ds_strstart s + 1)) as [s2 hh]. cbn [fst snd] in *.
    destruct INS as (I2 & _ & K2 & Q1 & Q2 & Q3 & _). destruct IF as (_ & _ & _ & _ & _ & _ & _ & _ & Eol & Esl & Epb & Elt & Edt & Ebt).
    assert (F : forall (f : deflate_state -> Z), (forall b a, kproj a = kproj b -> f a = f b) ->
               (forall x a, f (set_head x a) = f x) -> (forall x a, f (set_prev x a) = f x) -> (forall x a, f (set_ins_h x a) = f x) -> f s2 = f s1).
    { intros f E1 E2 E3 E4. rewrite <- (E1 _ _ K2), E2, E3, E4. reflexivity. }
    pose proof (F ds_strstart kp_strstart strstart_set_head strstart_set_prev strstart_set_ins_h) as Fstr.
    pose proof (F ds_lookahead kp_lookahead lookahead_set_head lookahead_set_prev lookahead_set_ins_h) as Flook.
    pose proof (F ds_match_length kp_match_length match_length_set_head match_length_set_prev match_length_set_ins_h) as Fml.
    pose proof (F ds_match_start kp_match_start match_start_set_head match_start_set_prev match_start_set_ins_h) as Fms.
    pose proof (F ds_w_size kp_w_size w_size_set_head w_size_set_prev w_size_set_ins_h) as Fws.
    pose proof (F ds_hash_size kp_hash_size hash_size_set_head hash_size_set_prev hash_size_set_ins_h) as Fhs.
    pose proof (F ds_lit_bufsize kp_lit_bufsize lit_bufsize_set_head lit_bufsize_set_prev lit_bufsize_set_ins_h) as Flb.
    pose proof (F ds_status kp_status status_set_head status_set_prev status_set_ins_h) as Fst.
    pose proof (F ds_wrap kp_wrap wrap_set_head wrap_set_prev wrap_set_ins_h) as Fwr.
    pose proof (F ds_level kp_level level_set_head level_set_prev level_set_ins_h) as Flv.
    pose proof (F ds_strategy kp_strategy strategy_set_head strategy_set_prev strategy_set_ins_h) as Fsg.
    pose proof (F ds_pending_out kp_pending_out pending_out_set_head pending_out_set_prev pending_out_set_ins_h) as Fpo.
    pose proof (F ds_max_lazy_match kp_max_lazy_match max_lazy_match_set_head max_lazy_match_set_prev max_lazy_match_set_ins_h) as Flz.
    pose proof (F ds_block_start kp_block_start block_start_set_head block_start_set_prev block_start_set_ins_h) as Fbs.
    pose proof (F ds_sym_next kp_sym_next sym_next_set_head sym_next_set_prev sym_next_set_ins_h) as Fsn.
    pose proof (F ds_match_available kp_match_available match_available_set_head match_available_set_prev match_available_set_ins_h) as Fma.
    assert (Fsm : ds_strm s2 = ds_strm s1).
    { pose proof (kp_strm _ _ K2) as X. rewrite strm_set_head, strm_set_prev, strm_set_ins_h in X. exact X. }
    (* [comment removed for export] *)
    assert (I3 : dinvR rm 1 false (set_match_length s2 (ds_match_length s - 1))).
    { apply (dinv_set_match_length rm 1 false false s2); try exact I2.
      - pose proof (di_ml _ _ _ _ I). lia.
      - intros X. discriminate X.
      - intros X. discriminate X.
      - rewrite Flv. subst s1. dsr. intros A. lia. }
    remember (set_match_length s2 (ds_match_length s - 1)) as s3 eqn:Es3.
    assert (LF : lzf s s3).
    { subst s3. constructor; dsr; rewrite ?Fsm, ?Fws, ?Fhs, ?Flb, ?Fst, ?Fwr, ?Flv, ?Fsg, ?Fpo, ?Flz, ?Fbs, ?Fma, ?Q1, ?Q2, ?Q3; subst s1; dsr; reflexivity. }
    assert (C3 : dcfg s3) by (subst s3; apply dcfg_set_match_length; exact C2).
    split; [exact (drun_lzf _ _ _ _ _ _ _ _ D I3 C3 LF)|].
    split; [exact LF|].
    split; [subst s3; eapply dsyms_keep; [exact DS | dsr ..]; rewrite ?Fsn, ?Epb, ?Flb, ?Fws, ?Elt, ?Edt, ?Ebt, ?Eol, ?Esl; subst s1; dsr; reflexivity|].
    subst s3. dsr. rewrite Fstr, Flook. subst s1. dsr. repeat split; reflexivity.
  Qed.

  (* [comment removed for export] *)
  Lemma fast_insert_run : forall n rm s syms, 0 <= rm -> DRUN rm 1 false s -> Z.of_nat n = ds_match_length s -> 1 <= ds_match_length s ->
    MIN_MATCH <= ds_lookahead s -> ds_strstart s + ds_match_length s + ds_lookahead s <= 2 * ds_w_size s ->
    1 <= ds_level s <= 3 -> lz_strat s ->
    dsyms syms s -> ds_strstart s + ds_match_length s - ds_block_start s <= zcovS syms + ds_match_available s ->
    iloop_ok n s
    /\ let s' := deflate_fast_insert n s in
       DRUN rm 1 false s' /\ lzf s s' /\ dsyms syms s'
       /\ ds_strstart s' = ds_strstart s + ds_match_length s /\ ds_match_length s' = 0 /\ ds_lookahead s' = ds_lookahead s.
  Proof.
    induction n as [|n IH]; intros rm s syms Hrm D Hn Hml Hlook Hsl Hlv Hst DS COV.
    { exfalso. cbn in Hn. lia. }
    destruct (istep_run rm s syms Hrm D Hml Hlook ltac:(lia) Hlv Hst DS ltac:(lia)) as (LZ & D1 & LF1 & DS1 & S1 & M1 & L1).
    rewrite deflate_fast_insert_step. cbn [iloop_ok]. cbv zeta.
    remember (istep s) as s1 eqn:Es1.
    destruct (Z.eqb_spec (ds_match_length s1) 0) as [Z0|Z0]; cbn [negb].
    - split; [split; [exact LZ | destruct n; [exact Logic.I | rewrite Nat2Z.inj_succ in Hn; exfalso; lia]]|].
      split; [exact D1|]. split; [exact LF1|]. split; [exact DS1|]. rewrite S1, L1. split; [lia|]. split; [exact Z0 | reflexivity].
    - pose proof LF1 as [F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15].
      destruct (IH rm s1 syms Hrm D1 ltac:(rewrite Nat2Z.inj_succ in Hn; lia) ltac:(lia) ltac:(lia) ltac:(rewrite S1, M1, L1, F4; lia)
                  ltac:(rewrite F9; exact Hlv) ltac:(unfold lz_strat; rewrite F10; exact Hst) DS1 ltac:(rewrite S1, M1, F14, F15; lia)) as (IL & D2 & LF2 & DS2 & S2 & M2 & L2).
      split; [split; [exact LZ | exact IL]|].
      split; [exact D2|]. split; [exact (lzf_trans _ _ _ LF1 LF2)|]. split; [exact DS2|]. rewrite S2, M2, L2, S1, M1, L1. split; [lia|]. split; reflexivity.
  Qed.

  (* [comment removed for export] *)
  Lemma match_run : forall s, DRUN 3 1 false s -> MIN_MATCH <= ds_match_length s ->
    1 <= ds_strstart s - ds_match_start s <= ds_w_size s - MIN_LOOKAHEAD -> ds_match_length s <= ds_lookahead s ->
    (MIN_LOOKAHEAD <= ds_lookahead s \/ ds_strstart s + ds_lookahead s <= 2 * ds_w_size s - 2) ->
    1 <= ds_level s <= 3 -> lz_strat s ->
    match_ok ws PBL OCAP s
    /\ let '(s', bflush) := fast_disp s in
       DRUN (if bflush then 0 else 3) 0 true s' /\ lzf s s'
       /\ ds_lookahead s' = ds_lookahead s - ds_match_length s /\ ds_strstart s' = ds_strstart s + ds_match_length s
       /\ bflush = (ds_sym_next s' =? ds_sym_end s').
  Proof.
    intros s D Hml Hdist Hmll G Hlv Hst. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    pose proof (dcfg_sizes s C) as (Sw & Sh & Sl & Shl).
    pose proof (di_str _ _ _ _ I) as Istr. pose proof (di_sl _ _ _ _ I) as Isl. pose proof (di_ml _ _ _ _ I) as Iml. pose proof (di_look _ _ _ _ I) as Ilook.
    assert (KML : MIN_LOOKAHEAD = 262) by reflexivity. assert (KMM : MIN_MATCH = 3) by reflexivity. assert (KXM : MAX_MATCH = 258) by reflexivity.
    unfold match_ok, fast_disp. rewrite (proj2 (Z.leb_le _ _) Hml). cbv zeta.
    rewrite (wrap32_id (ds_strstart s - ds_match_start s)) by lia.
    pose proof (dinv_tally_dist 1 false s C I Slz P0 Sst (ds_strstart s - ds_match_start s) (ds_match_length s - MIN_MATCH) Hdist
                  ltac:(lia)) as TD.
    pose proof (dcfg_tally_dist s (ds_strstart s - ds_match_start s) (ds_match_length s - MIN_MATCH) C) as C5.
    destruct (tr_tally_dist s (ds_strstart s - ds_match_start s) (ds_match_length s - MIN_MATCH)) as [s5 bflush]. cbn [fst snd] in *.
    destruct TD as (I5 & (syms & D0 & D5) & Hb & P1 & P2 & P3 & K5).
    pose proof (kp_sn_fields _ _ _ K5) as SF. destruct SF.
    assert (Fsm : ds_strm s5 = ds_strm s) by exact sn_strm.
    (* [comment removed for export] *)
    assert (I6 : dinvR (if bflush then 0 else 3) 1 false (set_lookahead s5 (ds_lookahead s5 - ds_match_length s5))).
    { apply dinv_set_lookahead; try exact I5; rewrite ?sn_lookahead, ?sn_match_length, ?sn_strstart, ?sn_w_size, ?sn_level, ?sn_wrap; try lia. all: intros L0; exfalso; exact (Slz L0). }
    set (s6 := set_lookahead s5 (ds_lookahead s5 - ds_match_length s5)) in *.
    assert (C6 : dcfg s6) by (subst s6; apply dcfg_set_lookahead; exact C5).
    pose proof (di_syms _ _ _ _ I) as (sy0 & Dy0 & COV0). rewrite (dsyms_unique _ _ _ Dy0 D0) in COV0. specialize (COV0 Slz).
    assert (DS6 : dsyms (syms ++ [(ds_strstart s - ds_match_start s, ds_match_length s - MIN_MATCH)]) s6) by (subst s6; eapply dsyms_keep; [exact D5 | dsr; reflexivity ..]).
    assert (ZC : zcovS (syms ++ [(ds_strstart s - ds_match_start s, ds_match_length s - MIN_MATCH)]) = zcovS syms + ds_match_length s).
    { rewrite zcovS_app1. replace (ds_strstart s - ds_match_start s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). lia. }
    assert (LZ0 : lzw s) by exact (dinv_lzw 3 1 false s ltac:(lia) C I).
    assert (LZ5 : lzw s5) by (destruct bflush; [exact (dinv_lzw 0 1 false s5 ltac:(lia) C5 I5) | exact (dinv_lzw 3 1 false s5 ltac:(lia) C5 I5)]).
    assert (LZ6 : lzw s6) by (destruct bflush; [exact (dinv_lzw 0 1 false s6 ltac:(lia) C6 I6) | exact (dinv_lzw 3 1 false s6 ltac:(lia) C6 I6)]).
    assert (Hrm : 0 <= (if bflush then 0 else 3)) by (destruct bflush; lia).
    assert (E6str : ds_strstart s6 = ds_strstart s) by (subst s6; dsr; exact sn_strstart).
    assert (E6ml : ds_match_length s6 = ds_match_length s) by (subst s6; dsr; exact sn_match_length).
    assert (E6look : ds_lookahead s6 = ds_lookahead s - ds_match_length s) by (subst s6; dsr; rewrite sn_lookahead, sn_match_length; reflexivity).
    assert (E6ws : ds_w_size s6 = ds_w_size s) by (subst s6; dsr; exact sn_w_size).
    assert (E6bs : ds_block_start s6 = ds_block_start s) by (subst s6; dsr; exact sn_block_start).
    assert (E6ma : ds_match_available s6 = ds_match_available s) by (subst s6; dsr; exact sn_match_available).
    assert (E6lv : ds_level s6 = ds_level s) by (subst s6; dsr; exact sn_level).
    assert (E6sg : ds_strategy s6 = ds_strategy s) by (subst s6; dsr; exact sn_strategy).
    assert (E6win : ds_window s6 = ds_window s) by (subst s6; dsr; exact sn_window).
    assert (LF6 : lzf s s6).
    { subst s6. constructor; dsr; try assumption. }
    assert (D6 : DRUN (if bflush then 0 else 3) 1 false s6) by exact (drun_lzf _ _ _ _ _ _ _ _ D I6 C6 LF6).
    clearbody s6.
    destruct (Z.leb (ds_match_length s6) (ds_max_lazy_match s6) && Z.leb MIN_MATCH (ds_lookahead s6)) eqn:EB.
    + (* [comment removed for export] *)
      apply Bool.andb_true_iff in EB as [_ EB]. apply Z.leb_le in EB.
      assert (I7 : dinvR (if bflush then 0 else 3) 1 false (set_match_length s6 (ds_match_length s6 - 1))).
      { apply (dinv_set_match_length _ 1 false false s6 _ I6); rewrite ?E6ml, ?E6lv; [lia | intros X; discriminate X | intros X; discriminate X | intros A; lia]. }
      set (s7 := set_match_length s6 (ds_match_length s6 - 1)) in *.
      assert (C7 : dcfg s7) by (subst s7; apply dcfg_set_match_length; exact C6).
      assert (LF7 : lzf s s7) by (eapply lzf_trans; [exact LF6 | subst s7; constructor; dsr; reflexivity]).
      assert (D7 : DRUN (if bflush then 0 else 3) 1 false s7) by exact (drun_lzf _ _ _ _ _ _ _ _ D I7 C7 LF7).
      assert (DS7 : dsyms (syms ++ [(ds_strstart s - ds_match_start s, ds_match_length s - MIN_MATCH)]) s7) by (subst s7; eapply dsyms_keep; [exact DS6 | dsr; reflexivity ..]).
      assert (X1 : Z.of_nat (Z.to_nat (ds_match_length s7)) = ds_match_length s7) by (subst s7; dsr; rewrite E6ml; lia).
      assert (X2 : 1 <= ds_match_length s7) by (subst s7; dsr; rewrite E6ml; lia).
      assert (X3 : MIN_MATCH <= ds_lookahead s7) by (subst s7; dsr; lia).
      assert (X4 : ds_strstart s7 + ds_match_length s7 + ds_lookahead s7 <= 2 * ds_w_size s7) by (subst s7; dsr; rewrite E6str, E6ml, E6look, E6ws; lia).
      assert (X5 : 1 <= ds_level s7 <= 3) by (subst s7; dsr; rewrite E6lv; exact Hlv).
      assert (X6 : lz_strat s7) by (subst s7; unfold lz_strat; dsr; rewrite E6sg; exact Hst).
      assert (X7 : ds_strstart s7 + ds_match_length s7 - ds_block_start s7 <= zcovS (syms ++ [(ds_strstart s - ds_match_start s, ds_match_length s - MIN_MATCH)]) + ds_match_available s7).
      { subst s7; dsr. rewrite E6str, E6ml, E6bs, E6ma, ZC. lia. }
      destruct (fast_insert_run (Z.to_nat (ds_match_length s7)) _ s7 _ Hrm D7 X1 X2 X3 X4 X5 X6 DS7 X7) as (IL & D8 & LF8 & DS8 & S8 & M8 & L8).
      remember (deflate_fast_insert (Z.to_nat (ds_match_length s7)) s7) as s8 eqn:Es8.
      pose proof LF8 as [G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15].
      pose proof (dp_inv _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D8)) as I8. pose proof (dp_cfg _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D8)) as C8.
      assert (E7str : ds_strstart s7 = ds_strstart s) by (subst s7; dsr; exact E6str).
      assert (E7ml : ds_match_length s7 = ds_match_length s - 1) by (subst s7; dsr; rewrite E6ml; reflexivity).
      assert (E7look : ds_lookahead s7 = ds_lookahead s - ds_match_length s) by (subst s7; dsr; exact E6look).
      assert (E7ws : ds_w_size s7 = ds_w_size s) by (subst s7; dsr; exact E6ws).
      assert (E7bs : ds_block_start s7 = ds_block_start s) by (subst s7; dsr; exact E6bs).
      assert (E7ma : ds_match_available s7 = ds_match_available s) by (subst s7; dsr; exact E6ma).
      assert (E7lv : ds_level s7 = ds_level s) by (subst s7; dsr; exact E6lv).
      assert (I9 : dinvR (if bflush then 0 else 3) 0 true (set_strstart s8 (ds_strstart s8 + 1))).
      { apply (dinv_fz_true _ _ false).
        - apply (dinv_set_strstart _ 1 false 0 s8 _ I8); rewrite ?S8, ?M8, ?L8, ?G4, ?G9, ?G14, ?G15, ?E7str, ?E7ml, ?E7look, ?E7ws, ?E7bs, ?E7ma, ?E7lv; try lia.
          intros _. eexists. split; [exact DS8|]. rewrite ZC. lia.
        - dsr. rewrite M8. intros _ _. lia.
        - dsr. rewrite G9, E7lv. intros A. lia. }
      remember (set_strstart s8 (ds_strstart s8 + 1)) as s9 eqn:Es9.
      assert (C9 : dcfg s9) by (subst s9; apply dcfg_set_strstart; exact C8).
      assert (LF9 : lzf s s9) by (eapply lzf_trans; [exact LF7|]; eapply lzf_trans; [exact LF8|]; subst s9; constructor; dsr; reflexivity).
      assert (D9 : DRUN (if bflush then 0 else 3) 0 true s9) by exact (drun_lzf _ _ _ _ _ _ _ _ D I9 C9 LF9).
      assert (LZ8 : lzw s8) by exact (dinv_lzw _ _ _ _ Hrm C8 I8).
      assert (LZ9 : lzw s9) by exact (dinv_lzw _ _ _ _ Hrm C9 I9).
      split.
      * split; [exact LZ0|]. split; [exact (di_room _ _ _ _ I)|]. split; [rewrite Z.mod_small by lia; lia|]. split; [exact Hmll|].
        split; [exact LZ5|]. split; [exact LZ6|]. rewrite E6str, E6ml. split; [rewrite <- Ews; lia|]. split; [lia|].
        split; [exact IL|]. split; [exact LZ8|]. split; [exact LZ9|].
        intros Hbf. rewrite Hbf in D9. exact (proj1 (fbo_run ws hs PBL ILEN OCAP tot0 TS TR HPBL 0 0 true s9 0 ltac:(lia) D9 ltac:(left; reflexivity))).
      * split; [exact D9|]. split; [exact LF9|]. subst s9. dsr. rewrite S8, L8, E7str, E7ml, E7look. split; [reflexivity|]. split; [lia|].
        rewrite Hb, (sy_next _ _ DS8), (sy_next _ _ D5), (cf_symend _ C8), (cf_symend _ C5), G6. subst s7. dsr. rewrite (zf_lbs _ _ LF6), <- sn_lit_bufsize. reflexivity.
    + (* [comment removed for export] *)
      assert (GEO : ds_strstart s + ds_match_length s + 2 <= 2 * ds_w_size s).
      { destruct G as [G|G]; [| lia]. lia. }
      assert (I7 : dinvR (if bflush then 0 else 3) 0 false (set_strstart s6 (ds_strstart s6 + ds_match_length s6))).
      { apply (dinv_set_strstart _ 1 false 0 s6 _ I6); rewrite ?E6str, ?E6ml, ?E6look, ?E6ws, ?E6lv, ?E6bs, ?E6ma; try lia.
        intros _. eexists. split; [exact DS6|]. rewrite ZC. lia. }
      set (s7 := set_strstart s6 (ds_strstart s6 + ds_match_length s6)) in *.
      assert (I8 : dinvR (if bflush then 0 else 3) 0 true (set_match_length s7 0)).
      { apply (dinv_set_match_length _ 0 false true s7 _ I7); [lia | intros _ _ _; lia | subst s7; dsr; rewrite E6lv; intros _ A; lia | subst s7; dsr; rewrite E6lv; intros A; lia]. }
      set (s8 := set_match_length s7 0) in *.
      assert (W8 : ds_window s8 = ds_window s) by (subst s8 s7; dsr; exact E6win).
      assert (S8 : ds_strstart s8 = ds_strstart s + ds_match_length s) by (subst s8 s7; dsr; rewrite E6str, E6ml; reflexivity).
      assert (B0 : 0 <= arr_get (ds_window s8) (ds_strstart s8) < 256).
      { rewrite W8, S8. apply (ct_win _ (di_cty _ _ _ _ I)). rewrite (cf_wl _ C). lia. }
      assert (I9 : dinvR (if bflush then 0 else 3) 0 true (set_ins_h s8 (arr_get (ds_window s8) (ds_strstart s8)))).
      { apply dinv_set_ins_h; [exact I8 | lia]. }
      set (s9 := set_ins_h s8 (arr_get (ds_window s8) (ds_strstart s8))) in *.
      assert (HM9 : 0 <= ds_hash_mask s9 < 2 ^ 16).
      { subst s9 s8 s7. dsr. rewrite (zf_hs _ _ LF6) || idtac. pose proof (cf_hmask _ C6) as HM. dsr in HM.
        assert (HS6 : ds_hash_size s6 = ds_hash_size s) by exact (zf_hs _ _ LF6).
        replace (ds_hash_mask s6) with (ds_hash_size s6 - 1) by (symmetry; exact HM). rewrite HS6. lia. }
      assert (I10 : dinvR (if bflush then 0 else 3) 0 true (set_ins_h s9 (update_hash s9 (ds_ins_h s9) (arr_get (ds_window s9) (ds_strstart s9 + 1))))).
      { apply dinv_set_ins_h; [exact I9|]. apply update_hash_range16. exact HM9. }
      remember (set_ins_h s9 (update_hash s9 (ds_ins_h s9) (arr_get (ds_window s9) (ds_strstart s9 + 1)))) as s10 eqn:Es10.
      assert (C10 : dcfg s10) by (subst s10 s9 s8 s7; apply dcfg_set_ins_h, dcfg_set_ins_h, dcfg_set_match_length, dcfg_set_strstart; exact C6).
      assert (LF10 : lzf s s10) by (eapply lzf_trans; [exact LF6|]; subst s10 s9 s8 s7; constructor; dsr; reflexivity).
      assert (D10 : DRUN (if bflush then 0 else 3) 0 true s10) by exact (drun_lzf _ _ _ _ _ _ _ _ D I10 C10 LF10).
      split.
      * split; [exact LZ0|]. split; [exact (di_room _ _ _ _ I)|]. split; [rewrite Z.mod_small by lia; lia|]. split; [exact Hmll|].
        split; [exact LZ5|]. split; [exact LZ6|]. rewrite E6str, E6ml. split; [rewrite <- Ews; lia|].
        split; [exact (dinv_lzw _ _ _ _ Hrm C10 I10)|].
        intros Hbf. rewrite Hbf in D10. exact (proj1 (fbo_run ws hs PBL ILEN OCAP tot0 TS TR HPBL 0 0 true s10 0 ltac:(lia) D10 ltac:(left; reflexivity))).
      * split; [exact D10|]. split; [exact LF10|]. subst s10 s9 s8 s7. dsr. rewrite E6str, E6ml, E6look. split; [reflexivity|]. split; [reflexivity|].
        rewrite Hb, (cf_symend _ C6), (cf_symend _ C5), (zf_lbs _ _ LF6), <- sn_lit_bufsize.
        rewrite (sy_next _ _ DS6), (sy_next _ _ D5). reflexivity.
  Qed.

  (* [comment removed for export] *)
  Lemma dinv_fz_weaken : forall rm hb s, dinvR rm hb true s -> dinvR rm hb false s.
  Proof. intros rm hb s I. destruct I; constructor; try assumption; intros X; discriminate X. Qed.
  Lemma dinv_hb01 : forall rm fz s, dinvR rm 0 fz s -> dinvR rm 1 fz s.
  Proof.
    intros rm fz s I. destruct I; constructor; try assumption.
    intros L. destruct (di_hash L) as [Ins HC]. exists Ins. apply (hc_inv_str_le _ _ _ _ _ _ _ HC). lia.
  Qed.

  (* [comment removed for export] *)
  Definition lzm (s : deflate_state) : Z := ds_lookahead s + cs_avail_in (ds_strm s).

  (* [comment removed for export] *)
  Variable flush : Z.
  Hypothesis Hflush : 0 <= flush <= 5.

  (* [comment removed for export] *)
  Definition NMPROG (s' : deflate_state) : Prop :=
    cs_avail_out (ds_strm s') = 0 \/ (cs_avail_in (ds_strm s') = 0 /\ flush = Z_NO_FLUSH).

  Definition LZPOST (M0 : Z) (s0 : deflate_state) (r : deflate_state * loop_out) : Prop :=
    let '(s', o) := r in
    (ds_level s' = ds_level s0 /\ ds_strategy s' = ds_strategy s0)
    /\ match o with
       | LCont => DRUN 3 0 true s' /\ 0 <= lzm s' < M0
       | LBreak => DRUN 3 0 true s' /\ ds_lookahead s' = 0 /\ flush <> Z_NO_FLUSH
       | LRet bs => bs = need_more /\ DPOST s' /\ NMPROG s'
       end.

  Lemma drun_dpost : forall s, DRUN 3 0 true s -> DPOST s.
  Proof. intros s [P _ _]. exact P. Qed.

  (* [comment removed for export] *)
  Lemma after_tally_run : forall M0 s0 s (b : bool),
    DRUN (if b then 0 else 3) 0 true s -> 0 <= lzm s < M0 -> ds_level s = ds_level s0 -> ds_strategy s = ds_strategy s0 ->
    (b = true -> fbo_ok ws PBL OCAP s 0) /\ LZPOST M0 s0 (after_tally s b).
  Proof.
    intros M0 s0 s b D HM EL ES. unfold after_tally, flush_block. destruct b.
    - destruct (fbo_run ws hs PBL ILEN OCAP tot0 TS TR HPBL 0 0 true s 0 ltac:(lia) D ltac:(left; reflexivity)) as (OK & P & SN & BS & FR).
      cbv zeta in P. cbv zeta in FR.
      split; [intros _; exact OK|].
      remember (flush_block_only s 0) as s1 eqn:Es1.
      assert (LS : ds_level s1 = ds_level s0 /\ ds_strategy s1 = ds_strategy s0) by (rewrite (ff_level _ _ FR), (ff_strategy _ _ FR); split; assumption).
      destruct (Z.eqb_spec (cs_avail_out (ds_strm s1)) 0) as [A|A]; cbn.
      + split; [exact LS|]. split; [reflexivity|]. split; [exact P | left; exact A].
      + split; [exact LS|]. split.
        * split; [exact P | ..]; apply (dp_flush _ _ _ _ _ _ _ _ _ _ P); exact A.
        * unfold lzm in *. rewrite (ff_lookahead _ _ FR), (ff_avail_in _ _ FR). exact HM.
    - split; [intros X; discriminate X|]. cbn. split; [split; assumption|]. split; [exact D | exact HM].
  Qed.

  (* [comment removed for export] *)
  Lemma dispatch_run : forall M0 s, DRUN 3 1 false s -> 1 <= ds_lookahead s ->
    (MIN_MATCH <= ds_match_length s -> 1 <= ds_strstart s - ds_match_start s <= ds_w_size s - MIN_LOOKAHEAD /\ ds_match_length s <= ds_lookahead s) ->
    (MIN_LOOKAHEAD <= ds_lookahead s \/ ds_strstart s + ds_lookahead s <= 2 * ds_w_size s - 2) ->
    1 <= ds_level s <= 3 -> lz_strat s -> lzm s <= M0 ->
    dispatch_ok ws PBL OCAP s /\ LZPOST M0 s (dispatch_spec s).
  Proof.
    intros M0 s D Hlook Hvalid G Hlv Hst HM. unfold dispatch_ok. rewrite dispatch_spec_eq'.
    pose proof (di_look _ _ _ _ (dp_inv _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))) as L0.
    pose proof (di_ml _ _ _ _ (dp_inv _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))) as ML0.
    destruct (Z.leb_spec MIN_MATCH (ds_match_length s)) as [Hm|Hm].
    - destruct (Hvalid Hm) as [V1 V2].
      destruct (match_run s D Hm V1 V2 G Hlv Hst) as [OK POST].
      unfold fast_disp in POST. rewrite (proj2 (Z.leb_le _ _) Hm) in POST.
      unfold fast_disp. rewrite (proj2 (Z.leb_le _ _) Hm).
      match goal with |- _ /\ LZPOST M0 s (let '(s', b) := ?X in after_tally s' b) => destruct X as [s' b] end.
      destruct POST as (D' & LF & L' & S' & Hb).
      destruct (after_tally_run M0 s s' b D' ltac:(unfold lzm in *; rewrite L', (zf_strm _ _ LF); pose proof (dc_ai _ _ _ _ (dp_call _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))); unfold MIN_MATCH in Hm; lia) (zf_level _ _ LF) (zf_strategy _ _ LF)) as [_ PQ].
      split; [exact OK | exact PQ].
    - destruct (lit_run 1 false s ltac:(lia) D Hlook ltac:(intros _; split; [exact Hlv | lia])) as [OK POST].
      unfold fast_disp. rewrite (proj2 (Z.leb_gt _ _) Hm). unfold lit_core in POST.
      match goal with |- _ /\ LZPOST M0 s (let '(s', b) := ?X in after_tally s' b) => replace X with (lit_core s) by reflexivity end.
      unfold lit_core. destruct (tr_tally_lit s (arr_get (ds_window s) (ds_strstart s))) as [s1 b]. cbn [fst snd] in POST.
      destruct POST as (D' & LF & L' & S' & Hb).
      destruct (after_tally_run M0 s _ b D' ltac:(unfold lzm in *; rewrite L', (zf_strm _ _ LF); pose proof (dc_ai _ _ _ _ (dp_call _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))); lia) (zf_level _ _ LF) (zf_strategy _ _ LF)) as [_ PQ].
      split; [exact OK | exact PQ].
  Qed.

  (* [comment removed for export] *)
  Lemma p1_run : forall M0 s, DRUN 3 0 true s -> 1 <= ds_lookahead s ->
    ds_strstart s + MIN_LOOKAHEAD <= 2 * ds_w_size s ->
    (MIN_LOOKAHEAD <= ds_lookahead s \/ ds_strstart s + ds_lookahead s <= 2 * ds_w_size s - 2) ->
    1 <= ds_level s <= 3 -> lz_strat s -> lzm s <= M0 ->
    p1_ok ws PBL OCAP s /\ LZPOST M0 s (p1_spec s).
  Proof.
    ltac2:(KReplay.run1z (kr_t_DeflInvFast ()) [] "#-};p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3p'4g0000S10g000NS11p,4DRUNg001oS12g002MS13g0032S14O1O1S15g003WS16g0045S17f0O4g004US18Q12Q14O1g0051S19f1O1O2S1:Q18g006OS1;g006lS1<f2!sN$8IS1=O2g009hS1>Q!tF$:ES1?Q!tA'@g00:jS1Af2O1O2!sS$<ES1BQ18Q1=Q19f3O1O2!s5$;Q1<f3O1!s<+g00<_S1CQ1>Q1@Q1A!sS'@O2O2O2S1Dg00=<S1EQ!u80=WS1Ff4!t$+!s2$Q15!s[%Gg00?1S1Hf5O1!uU%@IS1If6O1f7O2f6!vm&Q15Q16Q17f7!vG$Ab!s8+p,2wsp,2hsp,3PBLp,4ILENp,4OCAPp,4tot0f8Q1Eg00C9S1J!sX&!sS&OCAPf9!s|$DQS1Kf:f9g00EmS1Lf9O1O3O2f0g00GGS1M!tER;O:Q!s[T<g00H_S1NQ!ym$I9S1Of=O1Q16O3Q!s='JUS1Pf>!s=+EQ!uP8?O4Q1Kf@f?Q1Lf?!uF%i207dr_poutpB1120i21!s7$end!s7$1!uh$L5S1QfF!x7$MKS1R!wM,G!vO$Nb!u89HO4!tv%Q1AfIO1!tf$!u2-P9S1SfJ!s?$h!s?+Q1>g00QWS1TfKO1!y\$?Q!{&-UO1S1VO2!uX%!sv-S7S1WfL!tw$TRO3!z%$6g00UnS1XfM!{%&WGS1Y!t:'FfN!vZ&O1Q!s='g00W`g00Y>S1ZfOO1!sI-E!s`'OfP!s=&S1[!s;'P!s;+O2pB1000Q!sC/Q!sC&g00ZWfRf;O2!sx$!|=+?!s%7!ug$\!us%]O1S1^O1S1_O1S1`O1S1aO1S1bQ1AfR!|p+!s2$!sy:aO1!s$,S1cO1S1dO2!tZ3!t&$eQ1S!s}-S!s}/c!sf%f!sa5!tj$gQ1T!sa-!s2$Q!t7'!v0%!su&!#3T$!sS&O3!#3S$!sx-!uR$S!uR-S!sp-!sL+!ty$!sL,!s2$Q!tl4!td$!sL,T!sr0!td'S!td/S!td,!|n<T!|n%UfTQ1LfT!#36&!u70U!u7-U!u7<V!u7-V!u7<!sL,!s2$!u74V!u7/V!u72!t<-W!t<-W!t<<!sL,!s2$!t<4W!t</W!t<'!vK<X!vK%YfXQ1LfX!vK3!tg$Y!tg-Y!tg<Z!tg-Z!tg6Z!tg/Z!tg0!sl-[!sl-[!sl6[!sl/!sS$!#6h=\!uS%]f\Q1Lf\!uS3!t?$]!t?-]!t?6^!t?/^!t?%g00\1S1h!sI$!}6%3!s%$]!~$,i!sk,=Q1iO3Q!sV&5!s?'g00\KS1jQ15!sy$]fS1k!#7v+ag00_?S1lg00__S1mO1g00`KS1nQ!s3'kS1oQ10!s3$aIS1p!s3+gS1qg00bKS1r!s;'c6S1sg00cUS1tQ1tg00d5S1ug00dUS1v!tb%e@S1w!tx$6O2S1xg00ecS1yQ!s<&5O2S1zO4g00fJS1{O7g00fjQ!t6&Q1uO2S1|g00gLf0f2Q1hg00h>S1}Q17O2S1~!uv$}g00h^f0f!w5$7O3dg00iJ!tH%f1O3O4S20i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4!x7$6!ts$f0i257__arith!sD$5S21fJfI!u$$iiS22fa!v7$kAQ1jQ19fbO!#:5$kcS2!#:Q$!s=0lGS24!s7&Q1j!s:%cS25!sN/O3Q!s7+c!ys%}Q!st/d!s;$!so%d!so&!{m&22ffO1!z^'!#C9$Q19ffO1O2S26g00m@S27Q11Q10p-0!t&$!s5&O2S28f1g00m`S29ffQ1<!s`':g00o<S2;!sQ%ffg00o\S2<O4n010!s#$20000S2=!tW&1O1Q1}p-0g0111S2>g011OS2?g011mS2@f0Q2<O2O1Q25g012JS2AQ1CQ1<f1O1f0!sA$1CQ1A!sr%=!#9B$S2BQ1Eg013\S2Cf!sO$Q!uI-g0155S2D!s@%S2E!t^/!#33'6!sC%FQ24f0g016Q!}Y$2!}:$S2GO2S2H!t=%Ig016nS2!#3$5g018LS2K!t:'LO4!sZ%Mi261xi272s3i282mln2001126000120127128O2Q!s|7f1!vt3O2S2Ni292s2i2:9hash_head!s{0112912:!#4,$Kfgff!v5+!s/%g019nS2OO2S2PQ2=g01;HS2QQ1}Q11Q2B!sV,11Q2EQ2Li2;1s!u13;128f1!tp21S2R!sO6:O3O2f1!z|,e!{r%1<hQ15Q17fffOfNf0O6!x3/Q2:!wp$!#Ev$!{/'7f1O4S2S!{T'!x+%!#9F%S2T!s>$N!sn'nQ10!z|%Ug01>KS2Vg01?dS2Wg01A>S2Xg01BXS2Yf1g01D3S2Zfh!tn&EMS2[!s4+FfS2\!s4%O1Q2V!s1$!#9/$!#Dp&!yv$O!s?2g01H?S2]!sD$2]!sD5I\S2^!sD%^!sD'!#FO,hO!#F+&g01K7S2_!v>%pB1126!s21E!s`+f2!#FJ$2`O1f1f3O1!#F>$S2ag01KQS2bf0Q1<fjO1Q1A!s,$2[f3O1O4O2i2<3InspB012<!#Fy&!}2%!s$%i2=2s'i2>2hh!z@3=1!~G$LifgQ1<fgO1fPO3Q1Qg01NLS2c!zO'9!sG+O2O3O1Q29fhQ1<!w'%Q28!z{2!ub%!#<k$!xp%!x^,UQ2VQ2WQ2XQ2Yf1Q2Zfl!sl%[!s/'\!s/%!x'%l!x';!s?2!w~,!s?3!wy+l!wy4l!wy+Q!wtA2aQ!wN'n!wN%n!wN0!wG=!w;7Q1QQ!v|'f1!#LN'EQ22!ta%!#8b2!v7&!vz-2Q2N!#3X>mfl!w[-Pf2Q!~Q=i2?2C2!uc$?i2@3INS!s3$@f0!#3i&!x6Hm!x6'!s/&\!s/%!x6%m!x6;m!x6;m!x6;m!x64m!x6Vo!x6%o!x6J!wz/Q!#<J'2f1O4!x/+!#5X23O4!xG&!#:e$2O2S2dQ24f2!#H#-!vl43Q2Zfo!vl'!s/&\!s/%!vl%o!vl4!tR$O!s?32]!s?$2]!s?4^!s?%^!s?'!vl-o!vlK!#4r'4!#4r%eO1f1f5!#4r&!w2+q!w2%q!w2%5!w2AQ!{r+p!{r7p!v,$!sG%!s9$}p-0Q2>Q2?Q2@f3!#@7+Q!#@2'4O1f3!#@2,!s^$!#@2'f!st$Cf4f3!|t1Q2D!s;%S2gQ2M!#>UN4!#>U4!}Q'qfpQ!#=_+f!#=_0gQ2L!#=Z7!su31!#=C&!z335!z325O2S2hQ24f5!z3@6Q2Zfr!z3'!s/&\!s/%!z3%r!z346!z3%r!z346!z3%!s?3^!s?%^!s?'!z3-r!z3T7!sV&f1f8!z04t!z0%t!z0%8!z0H!vN%6O2S2iQ24f6!vN@7Q2Zfs!vN'!s/&\!s/%!vN%s!vN47!vN%s!vN47!vN%!s?3^!s?%^!s?'!vN-s!vNT8!vN,9!vN4u!vN%u!vN%9!vN?Q!}V+t!}V7t!}V-8!}V57!}V78!#h?$!}V+8!}V0j!st$Cf8f7!}V5!s;$S2k!}VR8O4S2l!}Y;uft!}Y-j!}Y1k!}Y;8!}Y8!#W%'6f8O2S2mQ24f8!yq@:Q2Zfv!yq'!s/&\!s/%!yq%v!yq4:!yq%v!yq4:!yq%!s?3^!s?%^!s?'!yq-v!yqT;!#8N%n!yt$<!yt4x!yt%x!yt%<!ytD!v04;Q2Zfw!v0'!s/&\!s/%!v0%w!v04;!v0%w!v04;!v0%!s?3^!s?%^!s?'!v0-w!v0T<!v0&o!v0$=!v04y!v0%y!v0%=!v0=!||,x!||7x!||-<!||5;!||7<O1f;!||-<!||0p!||&<f;!||5!s;$S2q!||R<!#;T<yfx!|y-p!|y1q!|y;<!|y;!yP4=Q2Zfy!yP'!s/&\!s/%!yP%y!yP4>!yP%z!yP4>!yP%!s?3^!s?%^!s?'!yP-z!yPT?!yP&r!yP$@!yP4|!yP%|!yP%@!yPB!uI'?!uI%{!uI4?!uI%!s?3^!s?%^!s?'!uI-{!uIT@!#9p+A!uF4}!uF%}!uF%A!uF;!{n,|!{n7|!{n-@!{n5?!{n7@O1f?!{n-@!{n0s!{n&@f?!{n5!s;$S2t!{nR@!{n=}f|!{n-s!{n1t!{n;@!{n=!xf%A!xf%}!xf4B!xf%~!xf4!s?$^!s?'!xf-~!xfTC!{1&u!xi$D!xi3p+01!tn$A!s0'2[fD!xo@!u4'C!u4$p+01@!u74!sB$^!sB-!u:,!s;&!u=RD!z},E!u:7B!u:+!vZ$[fE!u:9!{%+!uo+!{+2!s>&!{/+D!{/5C!{/7DO1fC!{/-D!{/0v!{/&DfC!{/5!s;$S2w!{/RD!{/<!u}$!u?$!{5-v!{51w!{5;D!{5@2]fE!xf+B!xf4F!xf+C!xf7C!xfTG!xf,H!xf7E!xf+!te$[fH!xf>!tt'G!tt+D!tt7D!ttTH!tt,I!tt7F!tt+!v?$[fI!tt7!zZ0E!zZ:E!zZ-H!zZ5G!zZ7HO1fG!zZ-H!zZ0x!zZ&HfG!zZ5!s;$S2y!zZRH!zZ@!w+$E!zZ-x!zZ1y!zZ;H!zZA^fI!xH+F!xH7G!xHTK!xH,L!xH7I!xH+!tI$[fL!xH9!vq$!s2,1Q!#A\&f0O1Q2Vf1O1O3S2z!tF&3f1O1f3f2O1O3!s_%i2A1a!tq$Ai2B1b!s1$BS2{!#ni$NiS2|!sd'Q2W!#pr$!sk$1!sk&12A!uY%S2!w>%!sV'4Q2X!sV+4!sV7~!we'!sV$5Q2Y!sV+5!sV630g01P8S31!t,&!#D9&PQ2Zp+01MO1O2S32Q2[!s5-3Q2\!s5-4O1S35!tE-fQO1f0O3i2C1z!w%$CS36g01PTS37!t9%33O1S38Q36Q!s9+2O1S39!s9-fPO1Q36!#~b$!s5%O2Q39f0!tp1O6Q38f1Q!tw1O6Q35f2Q!t~1O6f4!s3&f3!s/$Q34fBO3O6i2D2E4!u#$Di2E2E3!s2$Ei2F2E!yB%Fi2G2E1!s2$Gi2H1f!s1$H!yQ02{Q2}Q2~Q3!v1'!u1$!tF+!yA'!s+812H!zu$g01Q2g01RQg01T6g01U[O5!|6'<fLO1!{C,O3f1Q19g01WAg01Xag01ZGg01[m!sZ,9fM!#4N'J!sZ$2g01]TS3:g01_5g01`Xg01bAg01cj!s_+3:fNO1Q3:p+01K!s_$3g01eTS3;g01g4g01hVg01j>g01kf!s_,;fOO1Q3;p+01L!s_$4Q1Ag01mOg01nlg020Og0222!tt,A!$9V$A!vJ+f5Q1Fg023Vg0252g026Tg0286!sZ,F!$9m$Fp+01N!sZ$6g029YS3<g02;6g02<Ug02>:g02?_!to,<fRO1Q3!ve$O!s_$7g02AES3=g02Beg02DGg02Eog02GW!s_,=fSO1Q3=p+01PO1O3g02I@p+01Q!|T,T!zb&Q!#Mj%!s2-\!s2+S3>fFO3Q1Ng02J[S3?Q1ZQ3>O1Q1!sd+3Q31Q!s@%!t++U!t+&R!t+-!s2$S3@!t/&!$9d$!s`%NQ3?f0!sz&SO1O3i2I1c!z}$I!s?$Q3@O1S3Ag02L4Q!sk26!sh%Q3A!si&R!te2!tb$V!tb&S!tV%B!te&S!tV;T!{s%!tQ-BO1S3Cg02MUQ!sf2!tQ+C!u</!tQ-YfW!tN&T!t?;U!t?2fWO1g02O6!sa2!t:'!sH%!t|/f0i2J1XpB212J!s+5!s^,T!x01g02PXS3D!vZ$fUf0fCf9Q1P!#9_%2zg02R3f2f!#69%K2Hk!tw$K!s+$A!s+$B!#8^&!$5K$Pf!$MI$3E!sJ-6S3FQ3F!#8X%!sA1O5f4f9Q1S!tD/SU!tD'!t>CS!t>'G!t>1HQ3!#5X%Q!sA1O5f9Q1T!t</U5!t<KT!t<'I!t<1JQ3J!t<'I!t<5W!t</VW!t<KW!t<'K!t<1LQ3L!t<'K!t<5X!t</X4!t<KX!t<'M!t<1NQ3N!t<'M!t<23f2f?f;f9g02YOS3O!tI/[2!tIJ3O!tI'P!tI1QQ3Q!tI'P!u_3g02\WS3R!tA/^7!tAKR!tA'S!tA1TQ3T!tA'S!tA6_YS3U!tA/a=!tAKU!tA'V!tA1WQ3W!tA'!sA0O5OAg02bcS3X!}Z&O2g02d>S3Y!$>~'!#sH0p+01SfV!sU%PfSf0O<!$Tw-!#sq+VO4Q!$?m%!s;,WQ21fTfQO7Q22fWO1!#A-$!#9M%UO!#CQ$B!#?&%0!#Uy$3Z!s6,@O3!#FB%Cg02e\!$T-++01Uf|p+01Pp+01OO7Q3=fXO1f4O6!sz+!s:&!t#$!s82!t%$!t^':p+01V!t^%!$3b$5!tF-g5S3[!tI0Vf}Q1~p+01Q!tQ$O8Q3:fYO1f:O6Q24!s4&!sm$g02h!$Uv8p+01Wf}O5!#m&$g02iaS3\!#6S%WO!xO$!#Mj+Z!#Mj6[O1fZ!#Mj,[O!#Mj+Q1}!yD$}f0O!$Dk$}!st,[!st7\O1f[!st-\!st-f0O3!sx$!sn1]!sn7^O1f]!sn-^!sn4!#Pq,!t3$!#Pq5\O!#Pq+_O!#Pq%f1!#P5%_f^!#P54!s;$S3]!#P5Q_O4S3^!#P8=]!t^$!#P8'f1!#P7/3]!#P7:_!#P76i2L2ECpB112Lf1!vn3\!vn7]O1f\!vn-]!vn-S3_Q17!wb&}!#V_&}Q2>!$A[%!sC%!s=&f!s6%S3`!s6&1!s6&a!#P3&S3bQ1EQ3a!sG&0!sG$!yW-f2f1!s}&S3c!#J1%3c!t1,3!tA%3`!sy'g02k!t\&f1!vG$!v3%1!v4$000i2M2b!}#%Mi2N2b!#KG$N!uJ&3!#Ps$M!s+$Nf0!vI&^!vI&S3d!vL0_O1f^!vL-_!vL+S3ef!#[r,}Q3d!v=&!s4%e!ub+!vd+!t8$_!w['!sS-!t@/`O1f_!t@-`!t@+!wD,!{U'^!{U:^!#7u$!$,X$2faO!{P'af`!{P5!s;$S3!$,b<!z~0_!t/$Q2Q!zv1!$,8:O!#Ww-!uz'a!uzBcO1fb!uz-c!uz3!zZ/?f0!sp0f1g02k_S3h!#PJ&S3i!z?+3h!t@,?!$8;$!z;$j!z;'j!{C+!sg,g02l!t5$!z19!#<B&}Q3i!#Wi$f0Q2@fd!u]$S3k!$Po$!y-%k!tQ&0!s%$!u<+@!|p&!sC%!#ZJ&2!$<v$!u='l!s@,1f0O3O!~Q+@!|X&3hO3S3m!uC'm!sW,3f2!sq,g02l`!|TAO1y!uN$O!#>1$!u#&3l!uW$O!#Xc$f0ffQ2<f!#]--!s8$!ti%!uY25!#3K/8!u$%!uQ'nQ18!sF'!sU'!~{/o!uI'oQ18!uC$!~o,mA!uAAP1m!u;$Pi2Q1n!s1$Q!uF'n!u@$P!s+$Qf0!zB,iO1fh!~q%p!zE&i!zE&S3qf5!u:$Q3pQ3qO2fOp+01H!#_kLj!#_k+k!#_k6hO!#U-&h!#_k$k!#_k0!t6Kk!t6,l!t67i!t6+i!t6%l!t6/!#3s/i!#3s9i!#<J,l!#3p'lfk!#3p4!s;$S3r!#3pHj!t+$!#3p3r!#3pC!v&:m!v&,n!v&7k!v&+k!v&%n!v&%!sk0n!sk'2fo!sk/!#\O&l!sk+l!sk%oO1!$;A'!vg%m!vg:m!vg-p!vg+pfo!vg5!s;$S3s!vgIn!t+$!vg4s!vgD!uk'p!uk'4fq!uk/4!uk&o!uk+!$F6%rO1O4f1f;O1f5frO1g02maS3tQ10f7!#7W$!$4,&1O2S3uQ24!vb'23O1O!~>+i2R1p!x<$R!sc,24!}\%!sT&!tK%!s^%!#3:$!#I'%g02n<Q10!$1U%g02oOf2!sU&4!t5$3S3v!uU$f9Q3vO!#4A'!s++12Rf1fsf0O5!u',sO2Q24fs!tR&1!u$%Q3!v{%!$:W%0Q18!#3W$f0fu!#:n,v!#3O%!#J7&f;!sn&2O1fXO6!s^+!s=-t!sf-u!sf+!t@'!sz&0!s`34O1fvO2S3wO1S3x!tY$!#4r%y!tL+0!v^,fU!tL53O1!u4/!w:+!tO/3x!tK%f0!sK,5!sK&S3z!t9-3wg02oo!s-$31DQ1@Q2GO2S3{!xD$6Q1@O!$j+$6!s?$!s<&2H!w_1S3|!sK&1@O2S3}g031lS3~g032H!s|%f!#]V$!y[$S2Ha!tR$SS40Q3}Q3~!t3'!t$/!sF$1p-0!s%+!#:e&!s%&g032lS42Q1mg033LS43g0348S44!sD%4aS45!s1%5JS46Q!s%4g035iS47!$kn%48O1S49O1S4:O1S4;O1S4<O2S4=Q!s{'6HS4>!s1%71!s-&RQ1!{$$S4?Q!t@$Q4:O2S4@O3S4A!sa+8!u+&8Y!u7$@O2!sT'9O2S4BO3S4C!sT%!s?'6Q!tk$2S4D!s9'7O2S4EO3S4FO3O3O3g039BS4GO2Q1lQ1!$R[%!$m-&39nS4H!s`$!s+,g03:LS4IQ10f5O2S4Jf5Q!$mT%O4f2Q!sA%3O2S4KO4f1!sc&!sI&f5!sG&4O2S4LO4O4Q!$n,'3:jS4M!$lp+sQ1t!s%$ug03;NS4N!sB:<2S4O!sB7f7O6Q1q!sA7Q!$ng%3<VS4P!tq$?!wS+Qg03=9S4RQ!sA&!t}$SO4Q1{O7O7g03=`S4TQ1tO1Q!u&<>BS4U!tK9!tb>Q!tM$>fS4VQ1x!tB'6Q!t=AQ!v<9!t8A1xQ1yQ4Q!t3&Q!vd:8O6S4WO7!tQC!uLA!w'+3!w-%!w0$XQ4V!$rq&iO2S4Y!tZ&S4Z!uhZ!u;:9O6S4[!trH3!tr,S4\O2S4]Q!$th+dO2!tr+^!v3E!xpX!tV%!tI$_Q!xv1S4`!xyx!uS%2!{j+a!y1$_!ua+b!vw;:O6S4c!y4ag03?MS4d!us$SQ4XO3Q1yg03@0S4e!tn-@O2S4fQ4]O3S4g!zv+!tH'!{j[g03@SS4h!tN'QO3S4i!t,'!wrAiQ4Rg03A6!s4$fg03AY!$}Z$3S4j!#3:'O8!s$1Q1|Q20!$z/$!$y{$!$yr$i2T4__x!#X@$Ti2U4__x!#<i$Ui2V4__x!#g3$Vi2W4__x!#}W$Wi2X4__x5!s4$Xi2Y4__p!sl%Yi2Z4__p!sl%Zi2[4__p!sl%[i2\4__p!sl%\!#;|=Q1Ef5Q24!#Nf$O2Q2`g03B7S4k!#=e%4l!#B;+3O2S4mf8!#Or%0f5Q1iO3S4nQ1Ef;Q18f7!%%\/f9!#em$!st,o!#H00f:O2S4pf>!#?A%;f7f9O2!%&5$f!$hm%!tM&Q1Cf8f9O2S4q!#?e$4qQ!$wp$!#DH1!s+G12T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\f0!tW$Fp+027O!#fx$!s8$b!#B7%7!#fK$4fyQ1f!#Ac&fyO2!s[/!sP'Q1=fy!#CP%7O1f5fBfpp+01Gp!#hB&Xp+022!#D]$A!%$6$i2]6__sat4!s6$]i2^!s6%5!s6$^!#xE$8Q3w!#Cv+!$cE&S4rO2g03BT!#l21xfwf:fufr!#jJ%!t|%5O!#F7$YQ3ZO!z3%Cp+01VQ1FfxO1fVO6f4f@!s['<!s[-2bf;f0Q!$Qi+yO1O!zM%C!sV'A!sV2!sh&6O1f0!sY2f5Q!$Uf$fWO6Q!$Ux$f[O6!tI718!#IN$xO2!#Hd%yO!#IL0!tO7!s\$!tP-xO2Q!#HX1!tN6fn!tP;;!#IE%!%Gj+y!#MS&!tQ?!u{-!se-f0O2S4s!sc'!y+$!t_9!~C342Q1mQ43!#Dv&>!s+$?Q4BO3Q!#Df$tQ4GO2S4u!sS'u!#Dg+!#Di+Q!#Dd3!#C{%2O2S4vf3!#D_,3!#DN1!s6'4K!sM/O4S4wO4f1!s9,!#De&!#<eu!%6F'!%E7'4xO1S4!w\$S4z!#=#3{Q!#D9CCkS4|!t`VS!t;0!sSG4f!#9i'!#Da}z!#>V'}!#>V:5O6S4~!tTF!#@^Z!#?y<6O6S50!tI-!uIG!#IU&S51!#=<D!#=4$!#=+$!#<|$!#<X$!#<P$!|i4l!#zu+!#yt-f!#yo'!#;~'4O2S52f5O2Q2e!#;S'!#;P15O2f8O2Q2h!#:ZW!#:N%!#:B-6O!#:B%24fxQ1fO2fx!sA-3=fyO1fAfPfop+01Wp+021O:!#9_$O@!#]~%xfw!#]~4!s;&_!v,'!#gr$1f2g03DOS53f{f0!%Aw&2I!ua%f1Q19f{!#_4&18f1g03F0S54Q3=f{O!s5$MS55!#>6+g03GhS56!sG&!sg+!#\<'!$MB%f0Q3;!$\l&8f1!sV&!so+!%2q,<!s?,!#8C%!t$%CQ1A!s0%=O!#zb$2!s$1i2_1v!x{$_!%'/78!t:%2Cfyfx!vR5!s;&!vR5Q53f|!vM;|!vM/Q!vH%|O1Q!vC/Q!v>%|O!sX,!v>9|!v>0|!v>;|!v>3|!v>+|!v>>!v9?!t3'2p!#A4&!#e?4!#Av%!#e?$zO!#e?&zfy!vk5!s;$S57!#e?G28!t+$!#e?257!#e?B2Cf{fz!tL5|f{!x9<p+0!#=H$!x<6p!$\T%!x?2!s=&!xB6!s@'!sa-!xH8p!$]U+!xK%!sU+!xN6!sB0!#A-+!t7%!#Dc%1@!xW[2Df}f|O!%7N>!vW=C!vW>C!vW9C!vW<CO!sa0!vW<C!vW3C!vW>C!vW6C!vW/C!|0g=!|0:=!|0,p!$aL+!#Hf$!w}&!%7_01!|/I>!t'$!|/2f1!|-@i2`4POS!#:%$`f!%7c&!xK=D!xK>D!xK9D!xK<DO!sa0!xK<D!xK3D!xK>D!xK6D!xK/D!xKF!ux63!ux&E!ux62!$^l2!s:$!ux+E!ux<E!ux+!sa$!$$Z$!ux6E!ux'2!s_,!ux<E!ux6E!ux/E!uxDQ!{//!$i-92A!{/1E!{//E!w0%!#8X&3!si&EQ!%:k&!#UK$!$7N7Q2K!$#k$S58O4!tk/!{P&B!tL$Q2QQ5!#z8-!wr,5!wr&G!wr64!w7&G!wr-4!wr,G!wr<G!wr+!sa$f4!wr:G!wr'!sy-O!wr;G!wr6G!wr/G!wr>!ug,6!ug&Hf1!%^1'EQ!#xH&!w2&!ub%5!u;&H!uv-5!uv,H!uv<H!uv+!sa$f5!uv2!$Xo&H!uv'5!s_,!uv-!#z,/!sB,!uv-H!uv/!$gc+!uQ$!ut3!zb'!$i692E!zb1I!zb/I!t-%!zb'7!zb,!%7r%!zbB7f6O2S59!zb8F!tL$!zb$!%tB'!ws&8!ws&Jf3!ws-52Q24f4!ws18!w8&K!ws-8!ws,K!ws<K!ws+!sa$!#`~$!ws-4!ws&K!ws'8!s_,!v{-!tc'!w_%K!ws6K!ws/K!ws,!v20!ws,!%?<%!u[09!tx&L!u[-9!u[,L!u[<L!u[+!sa$!#bT$!u[-5!$`A-!s|%!s_+!tc6!uG%L!u[6L!u[/L!u[,5O!zN;I!zN:I!zN1M!zN/M!t+%!zN';!zN+18Q16f:!#Ol$:!zUC;f:O2S5:!zU8J!tS$!zU$:O!%9d37!t1%7!wf1<!w'&O!wf-<!wf,O!wf<O!wf+!sa$f<!wf28!wf&O!wf'<!s_,!vp/!%;F&<!sB0!wf-O!wf/O!wf,8!wf48f=!ta&P!uD-=!uD,P!uD<P!uD+!sa$f=!uD29!uD&P!uD'=!s_,!uD-!w0%9!w0%9!u7&P!uK6P!uK/P!uK,9O!z19M!z1:M!z11Q!z1/!$R5%!z1'?!z12>!tt%>!z1C?f>O2S5;!z18N!tS$!z1$;!z1,8f?!vl&R!wO-@!wO,S!wO<S!wO+S!wO$@!wO2<!wO&S!wO'@!s_,!wO4<O2S5<Q24f<!w>&S!wR6S!wR/S!wR,<!wR28fA!u8,T!u8<T!u8+T!u8$A!u82=!u8&T!u8'A!s_,!u84=O2S5=Q24f=!t|&T!u86T!u8/T!u8,=O!yb7Q!yb:Q!yb1U!yb/U!t$%!yb'C!yb2B!yb%B!ybCCfBO2S5>!yb8R!tS$!yb$>!yb/C!w<,V!w<<W!w<+W!w<$D!w<2@!w<&W!w<'D!s_,!w<4@O2S5?Q24f@!w$&W!w<6W!w</W!w<,@!w<0!tr-X!tr+X!tr$E!tr2A!tr&X!tr'E!s_,!tr4AO2S5@Q24fA!t^&X!tr6X!tr/X!tr,AO!y-5U!y-:U!y-1Y!y-/Y!s~%!y-'G!y-2F!y-%F!y-CGfFO2S5A!y-8V!tS$!y-$A!y--!vv,Z!vv+Z!vv$G!vv2D!vv&[!vv'H!s_&[!vv6D!u%%D!v_&[!vs6[!vs/!$`;+fD!u,&!$>Y%!t`$\O!#sB%fJf0!#t]'!#AL%2XO1f}O6Q18fI!s9,!si2]!si'!uh,^!%vc$fK!sx+!#Q\%2YO1f~!#yY$!sT+]!x9+Y!v>$J!$dc%1!#F&%^!vP%!%\'50O4S5B!t1$7g03HE!$h%4^fG!xr$f?!#z;/Z!u'&NQ1}Q17!$P[$5C!vf$V!#Uc$Hp+01aO!%sg&!$f?$b!z''!zE-!$AJ%!wE'cO1!$/Z+fLO2O1S5!~N$8Q5D!w`,!$Wc+!$#g>012CQ!tg'!u3&!&,`%!to$`!to2aO1O2g03IjS5!}V'b!w#+!$[G$5F!z>&24!sH9!zW%!wh,!sg4G!s?,!#ni-!sI'!sD-!sr+G!sh-3O2O2S5H!t0,c!t0+_!t0%I!$1x$JLS5J!sJ&d!#6\%S5K!u63!sA'!t;'!s>3S5LQ55!ty-55!sH,!s],L!s;-!tr&M!ss,e!ss+!sT$3{Q3|Q40Q!$DF&!#ZT&!#{D$!#{@1!#zk&2!#{J5!ug$Of2!$A'0!s]9v!sM/O4O4S5P!#{@D!$7MFVO2S5QQ1y!$:Q,UO1S5RO2S5S!$5n3!#|Rs3Q!#|=%5T!#|=25U!#zV|5T!#x3'V!#y3:4O6S5W!uty5S!ud4X!udw!$<l$!x7+S5Y!tfD1yQ1z!#~y5~!#{SU!#{M78Q1Vf0O2S5ZQ!$88$4m!#]s$NQ10f3!$7e15[!#6y0!#{`$\Q!#_A$5O2O2f8!#{EQ!#{?%S5]f0!#8#@iO!#8#-R!#8#$^!#8#%^!#8#+!$aE&O2O2Q24p+01hQ1fO2S5_!s3&Fp+02eO1f9!$6r$_p!#ZU&`O9!$6h&a!$6X$6!s6$ai2b!s6%7!s6$bi2c2z!$6t$ci2d2H!s2%di2e2z!$7D$ei2f2H!s2%f!$RO$!$RU&g1!$}I$gi2h2_H!s2$!tf&1^O1f{O6O8fLfCO6!#<e4LO4!#=7/_fH!#=7%Qf0!$7Q%7g03Jn!sD&p+01\O3fMfDO6Q1QfMO1g03LS!t#1Q3hfNfMf1Q!#:Y'`O!#8f&!$wQ%!#8F0!sE4!#:V0!sE2S5`!s?,!#:V3\!#:V'`!sr/`!sh-!&F[$!t,+a!t,+!&BI%0Q!#:K'bO!&L/'3Q1^!$U&%5a!u:5bO1Q!s>%!#:Z0!s>'S5bQ5a!#:Z-a!sH,!s],b!s;-!tv&!sp'c!t0+!#:T5!$By<!s%-!$7n2!$Uf'!s%2<O1S5cO1S5dO1S5eO1S5fO1S5gO1S5hO2S5i!sj05eO2S5j!$8Z$5kO3!$8\$5l!$91<!s^%gO2S5mO3S5n!sw1!|v$o!s\4=!$9g&5pO3!t5+q!t5&!s/,l!ub<5hO1S5rO2S5sQ!ty-t!sX3!t`+!tU,@Q4t!$Xn$!s[&!$;4&!s/,t!$;=-!s$/!$;I>L!#>L-S5vf9!sF0!#>|&9!#?U/8O2S5wf9!#?--!$;k+!sO-7O2S5xf6!t1/y!s^1!$Z,,!tA:J!t72!tpG9O2S5z!s_4!tF0!$=CC|!#<$N!#>69;O6S5{!$=xM?Q4x!~H%|!#3x$}!$W3+!~'%~!#<>,!#=\U5~!#C$,!tB$5RO1S60!t=$61!#C,'!uG9<O6S62!$=_G!v^g=!$^jA!#D%+!vN&63Q4VQ!u=+!vCZ!s|&UO2S64Q1y!sw,!s^A!tL&4!tL+O7S65!$W'^Q63!$>G066!su`4SQ1yQ5}!su+7!suf!ug+S68!y,D{!yOZ!vDA1!$EjM!sS%!$Ej,S69!$CuZ!$E@;>O6S6:!$b~g5|O2S6;!w02<!yma;!vO$!$GY'6=!uxD!$d&D!$G[t?O6S6>!$_4D51!{]H!#6:+!$^82!$H+[W!s+$Xi2i4__x6!s4$ii2j4__x7!s4$ji2k4__x8!s4$ki2l4__x9!s4$l!#LI/B012[!s+$\i2m4__p!$^x$m!#BHM1BQ1Ef9!#Lo%7!#D$2f6O2!$]-&!sP$<!sP&9f!%8d+8f2f7O2S6?!sC+!&eo'8f:!$1`$8f3f:!s/%4f5O2S6@!sT&:!#N40Q1BQ2o!sB&<!$J{,5<fC!sg%<!#{E$!sH$=Q15O3!sU,i!s3+>!s~3!#O1/?O2fI!t#&=Q!#uo$aO!$_CX!#OfN!$_a4!%6j$j!s+$k!s+$l!#P8-!s+$!$_y%!s+$m!$Lc-cO!$Lc'p+01f!$_p$!#Ic'gO!#JQ&c!#I3+f3!sD,O3!sS15aO2f5!sH/!s}&j!t?/=!s{,fTf4f6f9f@f:fnf}p!%DJ&mp!$`\&3p+02Dp+02^OK!#P|$!#Pr$!#Ph$!#Pb$!#P\$!#PV$!#PP$!ww'6fM!xe%M!#oS%e!u=$}Q3h!#dv$6AQ31!s7'}!%G;%0Q4kQ3~n0112B!%ED&i2n1e!|2$ng03N9!#fS$6S6BQ4kg03NUS6C!#TD11F!%hR%!w:$!%c0$!#q&%HfQO1Q24fQQ1j!yP1f0O2i2o1H!uB$o!tB$JQ6AQ!t9$Q6!#e8+!t+'!ss%18Q1jfQO!#fs21<!&r=&E!#V4<!&r@$!#V1&Q3;!&rD%1S6!#g7%6!#g7%f!#x#+!vz%RQ1;Q19!sh1O!#gS9!#l%$!uN-!#TL-`fIO2S6EQ11!uZ,0!uZ'1!uZ&6fPO2S6F!t'10127!#jV/!#mF%5ZQ1H!t-&bfKO2S6GO1Q!se6!#i00!#TT%!sa'afJ!v+%HQ5FQ5HQ5I!t+$KQ5MQ!#e<V5P!#M#-!#dD_!#d9%!$t[&!#ANe!#?i;!#b8G!#=3]!#<I@_!#`uvQ!#_5$!yo$VO2Q!#^848!#^8;!#4:F!#]d'12g!#]M%`!#t['!z-%Q6!$</$6H!tV&O!|I1efNfEO6O;!#]w13hQ2KfNfMO2O4g03O4fOfN!%Eb$QQ2KfOfNO2O1g03PZp+0!%|3$bQ2KfPfOO2S6If{!}8&6GQ11Q!%]c$cQ2Kf0fPO!$F$&7Q!%hX$bQ2KQ6G!sb%JQ1h!%i3$p!#[$-!%j|$6JO1!s@-3e!%cQ&Op!#[U11O!sS&O!sS5P!sS4P!sS&P!sS5A!sS4A!sS&A!sS5S!sS4S!sS&S!sS5T!sS4T!sS&T!sS5W!sS4W!sS&W!sS5X!sS4X!sS&X!sS5F!sS4F!sS&F!sS4!%tS$!sS/3<!sS%!s@,!sS+!&1o$!sS/2]!sS%!s@,!sS,^!sS4^!sS&^!tU5!x]43!x]&3!x]53R!sS4R!sS&R!sS5U!sS4U!sS&!s@+3eOAfPfGO6O5!{A%2^Q6IO2Q!%ez93hp+02_Q2KfQ!#9\$K!s[$!%gm%!%f+63hQ6KO4Q2KfR!#<k$1!tp$!%O/+1f0Q2KfSfRO2O3!|}&2KfTfSO2S6L!#~n43hf0O4S6MQ1Qf1O!}M&2ef2O2!tQ8f3O4S6N!#>4/9!'>]$S6Oi2p2D4pB112pi2q3LF!s3%qi2r2C!s2%ri2s2I!s2%si2t2s!#6/$t!#3y46LO4!#3f%UfTO2S6P!tq+dQ2KfVfUO2S6Q!t{:Q2KfWfVO2S6R!#ke1j!v1%S!s8$B!ut&!sk<2fZO2O4!tI&jQ2Kf3f[!#?}$!tm$4!%`u&!#6455f]!%48$!vQ/Q2Kf6!%^+$O2!v&%!v<%!vN%!va'u2C!&/@$ui2v2I!s2%!$if$7!#nB3Q6S!vN%!uY%kfTO2!uK=!sL&l!va%TfY!uX-i!sF,m!v^%U!ux$!ue&!sA&nfWO2S6Vf[O2S6W!uu9!sR&ofXO2S6Xf\O2S6Y!wT&!$/U%2lO!$/U&!sb&f0O2S6!#PL$CS6[!w=%!sS%0!#Ie$R!#:u%!vq/!t;%20fYO2S6\f]O2S6]O1O2!#Gw$!&u|$r!s+$q!s+$p!s+$u!s+$vfXfOf;f:f0f1f2f3O<!sJ-q!sb-sf1f0f5f4f3f2O:Q1:!#:z&P!s+$!|]2ff2O2Q6NQ6O!#Gb$Q3:f5!#3W$!#GP2!#GJ$6O1Q3;f6!|f%!#vN%6!#vN%f!%#p&!#G>%Q3:!s9%9!sW%!#=i&S6_i2w2Y1!yL$w!yj%!yv-r!z6'!}4:P!yd%6Q!~v,Q6R!|z>X!y#%`!{S7Y!xo%a!ul$!vK&T!}40!sZ52!|d%!t@>3!|j&!tm%m!}A%^!}O-5!%f^&!}O66f`!}O+jQ3:Q2Kf7fa!tA%!w`:Q2Kf8fbO2S6b!wj$Q6b!wk%c!wk&c!wk%!s>$!wl2!s:&9!sZ&!#BY,!~]8!w}-u!~WBT!wq&U!ve46W!v_=!}>%!vY$lQ6]!~=121fZO2S6df^O2S6e!~=?22!~b%ff_O2S6g!~=,<p+02o!~=,jfaO2S6h!v}7f1!t9%i!vh&iQ3z!#Oa&b!~[&!|D$S6!#R#,!%113!t<&!t29!t`%31!%n%$S6kO2S6l!t=$k!tQ$!wy$S6m!tG$!t6;9!t67!sm-!tX%3!'4v/6n!u>$f!xg0!#Os'jf`O!$@P0]!$@P$24O!$@P%!#{$%!%YA%!$@P0]!$@P$]!w7&!sI+!$@P+24O1Q4rO2!|@$!sd$!t`&!uE%3!%YM%fH!tQ,^!tQ&5!tQ'!#|>%!wL%!tQ&!sP$_!sP&6!sP'c!sP&6!|Z>p+033O1f`O2S6o!xc&o!v],3!|O1fd!tx&!%]I%S6p!$_i%0fa!tN&8!tN'f!tN&9!tN$!$%q&2:O!#\Y%3!#6Y%q!$#`1!sH5r!#C{%!$$p&!sH5s!s?,!$%w23!%'[$!sD'!#Do&6s!sh-!$;[$6t!t0,;!t0+!%Uq$6uQ!$%},2<!$;z&6v!u43<!$=J8!sY-w!$=J82<!tm/w!s;-!tm&x!ss,=!ss+yQ!$%t9!|4$!s%7!#~U2!#~L&5j!$#A0;O2S6z!$$p248O2O3S6{!#~v-6|!s|&6|!%;+C5Of8!#|T1!#}{'Jf8!#}\1!sQ'5v!s1+!sb1!sG+w!sb1!s?,y!s{3!#Yxa4z!#{1+4xO2S6!#uM+~!#pL`}!$@5/!#|'%70!#[2I!#x?E!ty+!tvgX!um'71!suC!$@wE!#wEU70!#wEM!sS%!#wE-72!#]RY5VQ!%Ttb!y\'!vb,3!suc!#vw/74!xPa4!vK$!%\P'7!$#TC!$Cc[5YQ5!zO/62!#vAp!s+$i!s+$j!s+$!&Fy$!#us0!#uYD8f4f!}D$6Q6?Q18f9f3O2Q6@Q4oQ1BQ2n!#;N%;!%@63;O2!%T8%f;!#t@,<!#t@-9!#t@-=!$DN177!#=R0f>!$XE$fF!#k:4!s+\!#t,T!#t#/!$E<%!#?I8=O1fjO2S78!#?I$78!#?I+=O!#?I0n!#<f%=!#Aw,F!sO+5O2S79!#tt$2@!$EU$7:!${^&2AO1!s?&j!s\/!sw'fnQ1=f=f7fSfTp!$zN&Xp+027p+02Gp+02Lp+02Mp!#dp%38OG!#f~,bi2x!$F-$8!s6$xi2y2z!$FJ$yi2z2H!s2%z!#gH-i2{3Bad!z&${!s+$h!%[`$!&'F/!s/&!sF$o!%y&'!y['^!#E5$^!#Dy%5!#E555O1Q3zO2!#N<&!sd-_O2S7;Q24f_!sS&6!sg66O!$_H+!%S2'O2f_O2Q!#Cp$!sv'a!t\%a!s_&8!ss69!ss/9!ss,bO2Q6qQ6tQ!#B2$6vQ6xQ!#@VU!s%2!#@e2!$Bo'=Q4E!#@9+7<!sP4s!$BH0cO2Q!$B+-7=!sX&!s/,<!$@c2!$@[8L!$Xe1!#@B&=!$>T/=O2f=!#@I/6!#@b+=!$?|?5xf5!t&5!s|$:O2S7>!$A:6!tI-;O2S7?!t3/!s22!sY5<O2!$@A-!to3!#B:D!#AZa!%hG%!$Zi'?Q4\!%p0%7@!sD43Q1!sD+AQ64!wr%!%q~/!#:SW6>!ttBQQ4RQ7@O!#tl4!#BN[5!#CBJ!#Bmf!#ARD!#BK@AQ4V!wN-!#hl$7B!#ETf7@!t&$S!x0a!$^S<@O6S7C!w,F!#C8C!#BcD!#B6~Y!uW;AO6S7D!$:\D!$_t\!%rnL1y!}j&7B!}U%!|?+71!$;U>!#D>sli2|5__x1!#<o$|i2}!s5$!$[=$}i2~!s5$!#{i$~i30!s5$3pB013!sY%!#E$R!s%28f7!$aY$8Q1Cf:Q1Cf;!%7Y$!$:w$Ef?Q24f3f;!#A`&7f?!s/%8f9O2Q77Q1!%^x&A!%^x-A!#Eh'!s5%f9!sA,f8O3Q1EQ5@!$t<$8fA!s|%!sE$B!#Ey-?!#Ey$2u!$;1:DO2!$6A$!#b65?f@O2S7E!#D-%EQ1CfAfB!#C}+C!$wn$!#FOm!#Faf!$;h$|!s+$}!s+$~pB1!x`$!#G#579Q7:!#AX%jO2!$:|&2!'5u'!s0%<p!#F$I!#GH+fj!#Gp,=f7f8fZ!#F@11`p+01dp!#FJ@O!#FJ-!#F@$!#F:$!#F45311B!{F$!{j%g!#F2F!sD-211000!s'$i322Hm!sr$!${x&3!#sI$UO6!v9&3!#sZ,<!s7-V!#sk%!#m5%!#id%3f\O2S7Ff`O2S7!%JW+!#mE7!sZ&4f]O2S7HfaO2S7I!#mR$7I!#:9$J!zX&J!#mR%!sF$!#mR1!s:%9!s-$S7K!zn,S7L!#u4@w!s+$!#u:&ZfQf=f<!#u:&f4O=!sL-!#uB62f1f6!#uD%0O;!v/+f!#p7>f3!#tq$3!uX%!$@l$Q7M!uX%f!#fZ&S7N!uZ,!+?X/!uU'!#s3&Q!#vX6g!#vX,6_Q1!+@[,!#hH%!+@[&!#uw-!tR$!%wj&!s8&!+@V&7Oi332Y2!|x$!#|^$!#v8TQO!#qE$R!#xQ+Q6`!#q=;aO!#v/5ZfYO2S7!$Bu+!#tQ&[fZO2S7Q!z5Af\f[O2S7R!z$&!&|0$7S!wN&S!z$'R!z$6RO1S7T!z'$!s1$U!wT5V!#wa4!tn'2!$$e&!tk>3!#O{$V!tk&V!tk%W!tk&W!tk'V!tk6V!{m&VO1S7X!th-!t6-7X!#y&=4!#xE%!w_$30!#xt$a!t1%Q!#xf$b!#y&;7fc!#y&$!z$,!#xa$dO2S7YO1S7Z!z5-Q7YO1Q!s9%!z2,!s<$!z3-!yd'!#xO<!zH&!#xUBV!z6&X!wY/!$%7$!wS;6e!#ze%e!wJ%[!wJ&[!wJ&!#xG$!#ze1!s:$9!s-$S7\!wJ:\!{V<g!#ym'oQ7G!w>%!#55$!#yW;5f^O2S7]fbO2S7^!$+n03!wt$0!w[+f0O2S7_!wL+p!&0]%0!wM1p!%n]+@O2S7`O!$?+&C!#z]-!t+3!#t4-S7a!t4%f0!s=/Q!sr7A!sr1!s`'!#u_+!sh01CQ4s!tg&b!ss,p+02n!#Xs+!#:d'<!s7-YO6!#;-%!s7&XO6!zo2!vt&6f_O2fcO2S7cO1S7d!zy0cO1Q!s9%!zy/c!zy0!#9pE3!&9w$!#9v&\fSf?f>!#9v+f5O>!sN-!#9~<3f2f7!#:$%1f0O<Q1D!#4>&R!#8l6h!#8l07O!{h3Ff7!#6]'!s2$!+QO&7ei342Y!}+$34!#8Z_R!}J&`!#:S+Q6a!|&;7P!#8Z3!#88&!~-$7TO!#6V>]!#@$$fO1S7gQ3;Q7!+78$7h!~5&h!#6Y&!sI$i!#6\3!s=$j!tE$!s1$k!~;/!yY'7k!y>+7g!s4&!y9'7i!y4-!wd'\!#8|1!#6;02!#A~$lO1S7m!z@0lO1Q!s9%!z@/l!z@0!v7&!#9r$3!$15E4!#3J$n!#9r%n!v?%!$#f%7!$#f%!s>$!v<4n!wX&nO1S7p!#5N9p!#9r=5!#95%!#9r$3!#9d$!&AS%Q!#9V$e!#9r;8ff!#9r$!{'2Q2Kf9fgO2O1S7q!u>&q!{1&!#9RJ!{L%!#9XC\!{4&d!x526gO1S7r!x+/6gO1Q!s9%!x+-6g!x+17L!v[0K!|#<^!vU+2Q7cO!$3r07f`O2!#<r$sO!#9>>8faO2feO2S7t!#9;+Fp+03!&<a&EQ6ZQ!&^\$!~k&!#4i$CS7v!#>p$!$Sw$9!#6[$WO6!wX7!t>&9fbO2ffO2S7wO1S7x!we&x!t'&!#6>K3!#VX$!#6D&^fUfAf@!#6D-f6O?!sP,!#6LC4f3f8!#6N%!$JS$=Q1G!}h'`!#6N6i!#6N37eQ1Hf8O1i352Y!#6#$5p!#63d`!y}&a!#7r+Q7P!y2<Q!#6307U!~u+7j!~j@^!#NT$yO1S7z!~m$!%@|$7{!wn&{!~m'!sI$|!~p4!s=$}!~s$!s1$~!#6-7~!{~+7z!s4&!#6-'|!{t/!~97!'-[$80O1S8!#8W%8!$eu'!wu&f!#6_1!sm62!#FT$S8!u4&82!$fa'!#7503fcO2S83O1S84!~//83O1Q!s9%!~/-83!#75<4fd!#75C5!}D$85!#75$8!$=7$86!ts&6!wF&85!#754!s:%9!s-$S87O!#75787!#75=6!#6P%!#3^$6!#7#$gO!#75+8!&yM$!#7579fi!#75$HQ2Kf:fjO2O1p!#6mO!|:%!#6sCf!{t%7F!xI77IO1S8!#zz%88!xC77^O1S89!x:/7^O1Q!s9%!#<I-^!x::!#C|&!x497s!#<:%s!x'%!$uY$Q8:!|K's!x'5!s:%9!s-$S8;!x':;!~Q<t!w}+5Q7wO!#8]0:fcO2fgO2S8<O!#8]>;fdO2fhO2S8=!#8]'3<!#]E$!#8]&!&vY'0g03R9S8>!'%i$!s=/SSS8?O!{q$!x5$CS8@!#:J$!st$2<!#Hi,!sx,Q3!#[h,<feO2fiO2S8AO1S8BQ!t72Q8BQ!t3'eQ1HQ8AO1!#97Q3!$|+$!#9=&`fWfCfB!#9=0f7O@!sR,!#9EI5f4f9!#9G%!'Nl&>Q!+r7%!#4T%a!#9K6j!#9K<!xy$If!#<W$32O2i362Y!#9V$6p!#9bja!|l&!$[b+iQ7!$[Y;7R!#9b1!#G2&jQ7}!|1=!#7e$CQ3;!s1$O2S8!$t\%8!$t\%!sI&E!#5<30!#5<%!sE$FO!#9V58F!~9+8C!s4&!~4'8EO!#9VA`!$RA$S8!#kJ$Q8G!$xJ+Q2K!'9%$!x3+7H!#9a1!sJ$2!#87$!t-83!#FQ$S8H!t-&H!#9o94ffO2S8IO1S8JO!#9o-IO1Q!s9%!#9o-I!#9o<5!#G5$O!#9o>6!~V%K!#9o%K!w\%L!ts&L!w\'K!#4j4!s:%9!s-$S8M!#4j9M!#9o=7!#92%!#4p$!#\1%jO!#9o+9fk!#9o;:fl!$Vv'IQ2Kf;fmO2!|3%=!#IhR3!|]-!#:#B7H!|9&]!xg%7c!xa7!#7x$N!vf&N!#:/7tO1S8O!xR/7tO1Q!s9%!#:/-t!#:/:w!xL?8<!xC&<!xC%P!t[&P!xC'<!xC6<!xC&<O1S8Q!xC:!~v<!#96$!x=$8Q8AO!#:/0=ffO2!#>`$!#:+=>fgO2!xg$!#]u0;O!$XN';f0Q!'OQ&2@!$,4$!xf+!#\\&!$uA&!s_$3?!w''!sr$!v8$\!%$:$!s_/Ip+034!t#&?!#:L$Z!#\7'!s7&a!#ou%;!#\4/?fhO2flO2S8R!t+$Q1ZQ8R!tk,<O2e!zl&8R!zf%<!#LiS!#:+%!%8\$!#:^&bfYfEfD!#:^2f8OA!sT,!#:fO6f5f:!#:h%4!#:h'!vb%If!#_7$2hO2g03TdS8S!#M-$7f8!$fM&!sV$9Q1E!'PB87O4!%tR%if7Q2Qf7!$UL+2l!sA&jf8Q2Qf!$W4%!{J$!%3+$jO!%vn8j!{t'!%vn$nO!%vn,!'8`$!sE'f!'S=&!sl%6f[!$;T$[!%vn>f!&:28k!tI$Q2Q!,/M+!se9:!uk+mf;Q2Qf;O1O3g03VFS8T!#@l%1F!+>E$F!sN$O1O3S8U!#A^'!sB$!#B&$!sB&Vg03Va!s{%<f>!sv$X?!s6-!#Xy$8UQ8VO2Q8T!ve,n!ve:!#[R$8W!sP,2!vh-!s8%!sH$X!vk&`!vk+!$@/&!+lu%8Y!v$9=O4S8ZO2S8[O2S8\O2S8]O2S8^O2S8_!vy+o!t]$Q2Qf=!xs$8T!u1-8_p+02<Q8TQ8WQ8^p+02l!sI,2O1Q8]p+01J!sI$XQ8\fe!sF%!u$$8[!'_Z4`!$]{+2!v-1Q!$[j1!sE4!wh$!$\k'!sE2S8`!s?,!%`n3nO1!sD-!sr'8`!sh-!%`n02!#jF'2o!t,%aQ!$]r-4!$]W'!u'14!$]o9!s>'S8b!$]o94!tg/b!s;-!%`_025!sp+cQ!$D<0Q21i37!$HG$9pB2137i387!s6$10!s7$8i392z8!s2$9i3:2H!s2%:i3;2z7!s2$;i3<2H!s2%<fBfCO7!xM$YQ8Zg03Y`!x@$!'bI%2np+02V!'aZ%!#ok&n!x%3!#op,!s8$!$cr-!w02!vp3!sE4!v@%a!sE,!x\4o!x\+3!sY1!sn,!x\2!}Q+3!%;c%!xY-5!xY:5!xY18c!xG:5!tR/c!s;-!xG26!sv+!%f$Z!s%%!%dk@!%f'$5rO1S8dO1S8eO2O3S8f!$I_3=!sg36zO3S8g!$JH%!$Ir+8h!%df;8!#x<$8!%fw1dO2S8!$dx'=Q8g!sv-!ss3!sc+!sX,AQ4D!sX?!uC5AQ!'?K&!u&&k!s[&!s/+!u328dO2!sl'm!s/'!$g+4C!v+-!t&+!%gn&!s/,h!tqF!w,'8j!%h}%!sx-m!sx4!s/+m!s/4!sJ7!%h-9!s$3!&|aC6O2S8n!&$=/;!$N}7!s<'7>f;!$Nv/4!$N[0z!$hG-!sQ1!%h-;!$Nj&5x!t&2!tYB?!sU25!t<1!$NSC!%aD`!'9D$6}Q64O3S8oQ1yQ!'9%5!tJ:!%aqC!%aDD!%`oE!$O/9:!$e-DR!$jU+!%GWf!%`d^!%\c0!t-:!%_iC!%_<g!tr97CQ!'C0G!%Im]!$L%0!sd:!'+oVX!%cQ/!sSA!{J&!$Vm$gQ4f!$L%-!$MnA!%aLE4RQ!'@^=!$Lw~!%a2%|!s+$}!s+$!%a>5!s+$m!#=VS1B!'?x%NQ10f:f8!#?;+f1!'@O,:f!#?%&!#T_$!&hI$8p!'6v%!#X\%8f<!%a&+<!$kS$1EfAQ24f<f7!sK$!$M'$2!%#$%f?!$kc3?!&IH&8f?!%ao$!sO$@!$Lh->!$kc%EfJQ18f@!'B'0B!%a6?C!$M'&BQ18fBf!'ZL&;fA!s2%!#ZI%!%bR$!#bC,!&L8&!'B%[!s+S!$M4f!%b&F3!'/g'1!'C'+!%'O$!$lF%9!'C-,!s6$O2Q6r!%ae+2:!#VB$9!$MS+!sz$!so'Q1!&S}%!s3%9!s0&fgf6f7fLfSfMftp!+X1&Qp+020p+02@p+02Ep!%Th&Pp+02Wp+03!#j[%P!$MS+3!#Jc$!#K5%!#K/$!#K%$!#J{$!sP$of2!$dD&O4O4!#QA%Q2P!&x]%2O!s/+!,6$'1E!#Tz+1O1Q1FfA!#Wj$!#Tt&1O1Q3<!s<%O2!sb-!#_<-6!,<j&8q!{R+Q1If!$d:$8rQ24!s5&p+033!z5,!sV&!tQ%9!tQ%6O!'t^+p,5flushg03[5O3O1S8s!#T]$t!s_%g03\Kf0g03]gO3S8u!th$5DPOST!,dY$3_CS8v!,d2&S8wi3=1oi3>2bsn0113=000300001013>O2i3?1r!&{x$3?!&}s+3=!v]01!v]9!uV%!v`6!s?+!vc0!uw&!v@3!#ZZ%Q8tQ8w!ts8S8x!tq7i3@2DQpB113!,6H%2O!$/Z/!'xI&!u212!+Q]$S8y!u,,2!xg%C!u&01!xg72O4S8z!xg0!w4$S8!'g\$!s5$p+035!xg-z!xg02!xg'!xM'|!sK$!x<03O1Q8v!$P:&S8}!v76S8~O2!uT33!w`+5!w`13!w`+5!u\02!u\73O4S90!u\0!$D@$9!'oX$!s5$!~Z%!u\+90!u\03!u\292!u\54!u\%!%=#%S93!xm99!#lz$@pB!$EH,!y|+!xQ9!u{&4!u{1!xj'95O2Q!v]$!t&28xf!$Yi$JQ3<fB!|b$`_!t$,B!{_1S96!t',B!{b1S97f5O3O6!s^'3tQ96Q!s<'i3A2oxpB013Ai3B2s!s2%B!$[Q$i3C1di3D1!,MB&R01!{`$3C13DpB212R!#_s&f=!#_p+!s9$30!s>$Q2Qf>O!+[D%3@ef1O1O4i3E3LS4pB21!+JD$3@i3F3DOK!s3$F!$\y11!$\y-212Ai3G2Y6!se$G!s+$!s2%!#7a$!s}%!#AZ$wi3H3Es!s9%!%pS$!,VW$!,Vl$q!s+$r!s+$s!s+$u!s+$vi3I2M!si$3Ii3J2M1!s2$Ji3K3Alt!tt$!tz%I!tz?012oi3L2M2!sR$L!sRC!sL$J!sL+1!sx;M2Hv!sR$M!sREN3Es!#m;$N!sSC!s+$_!sL7!'49$!sF$`!s+$!&#=$7!uG-!y502Cf1O!vR$2R!s\%i3O3PR!x[%O!tW?!xN%P3EC2!w:$P!s+/i3Q3Rhh!s3$Qi3R3I!s3&Ri3S2CH!t,$S!s+$R!w3G2<!sL7!ud'212n!tL,2oi3T3EC!xy%T!s9%!s210!sQ$013T!{$BL!sX,2L!}t$}Q3_!+4]$!%bn>1[f^p+01Zg03a:S98!sH-f^fXO4f[f8!%b{9f^O4Q8Sp+01]f_f0!#v@-1\O1Q6[!s6$!%tR15O!%AF`!$s9$!&8Y'9!#R~+99!#LKBQ10!$DZ$!u[+1O2S9:!#FT-f!&ei,!vA$O!so%5Q19f_O1fA!']I+!ua+1!%RK%Q3:f`!#9L$;!#7h&!#{r1faO1Q3;fa!sM%<!#F9$9<!#{p$!+>M$=O2S9=!#9|$8Q3:fa!ty%!#IP+!$XB2!tT'!tE9f!t@/!'e}%9>Q!t13!uG&!&b}$9?!t<9A!t<D!t`&^!u^0@O2S9A!tG$@Q!%St%!t1:!&eZ$!vu/f!+|8+!sj+1!%2L%1!+K:-S9BQ!'?w,!,kV$!t21!wn'!t2&O2!#QE;!#d=2!#g-&6z!#d{+!%K`/!'}C4!#`q0O!%0z'!#`O24J!&J?-O!%1M/v!s\4!s658nO!%/w~!%/w,!%/S,!%/q'9CQ4R!%D=+!t/`9CQ4V!%JXL!%&5~!%&5i!&$f/[!#Z+s!']p9!s%+76Q!,K^$!#qX'f7f3O3!$~R$!s;,8!#Wj$4nQ!'r>$4pf=O2f?!#Ur{!'^',EQ!}n$!}L&^!#480!#U2%F!sA+5O2!#4_'j!s?/!sZ'!sn/=f1f7fBfgflfmf~p+01YO@!#7x$!&%v$Q3:f_O1f@O6Q!+PS$f>O6Q!+Pn%BO6!#8GBBQ!$i1,f`!$i-4!#8a$!$gB$9!%$G%!#7g:1!$i'/1]!|o%!#6`$;!#::-O2Q!sr7A!sr1!s`'!t3&!&xt'!sh&!$hx-!yO1!&2x8vf1Q4KO!&V6Z!#cOB!%;r/!#mZE7BQ4QO3!#e3,e!s+$fQ64O3!#e>0S9F!#>h+F!}/U!v=1BQ18f0!&{&$!w`$!'Qs%!#`-&3O!#`--!#:3$!#b]%Q8p!sN,4O!$s\/!|N>f!xK'!x2$!x<5Q1=!{C%5!#@=&!{2JF!yH'7v!xh7!#C6D!#5R999!x^G!&62,S9G!wh,G!#CRF7uQ1EQ9:!#>2%5!vd3f!uU'!#CR%X!#CR+F!u}$=!u}+3!};+8@p+01VQ3!vS%<O6Q1Hf_O1e!#C}:!$=z'!~G$!$<2$1^!$=w6!s\$!$=w0!x&$!$=w,!s_+Ip+01UQ1Z!tU$:!x&118Q1If_!uM%]O2e!$:`$3^!+Jt%]f_Q2Qf_O!$:J+!$546`!$86&1^f`Q2Q!u7$!+]]7!+]F/!sr8a!$9i&!sx&!+\z'faO!$9c?b!tS+afcQ2QfcO!$6@%!tS+!+^c%1!$8N1!''/$S9H!tj&d!tj;dO4S9IO2S9JO2S9K!ts+b!sl$Q2QfdO!$7]-!t@$9KfnQ8TQ9HQ9J!uI$!$7:%dO1Q9If<f1!#f&+d!#f&Uh!#bH6!s<%!#bEE!,[U$!#bE?!#d5]1fO!#d58!s?%!tnGg!tnDS9L!tq7p!#d/;1fO!#^\,!#cv5jO!#cv2!#c2%!#cS11h!tk'|Q!#bi89!%?D,!#bi31!x%2!#bi'1!x+1!#a},!#bF11i!tO&92Q!#a\;Np!#a\9!u~1!#a\4!&Rd%95O2Q!u?$!sq29L!#aK-iO1fF!#`d$iO1fGO!$HU$!$Ha$B!#Z4:!#`C01bfd!|V,!s9%c!s>$Q2Qfe!#`C-0O!+23%!t]%!#`/30!#Z_4U3D2'pB213!#='$L!&Ra%1020101!&{x$!#XX'Bi3V3AI!$=A$Vi3W3ML!#[E$Wi3X3P!s3&Xi3Y3LZ!s3%Yi3Z2D!s2%Zi3[3LF!s3%[i3\3Fsm!s3$\i3]3Fpl!s3$]i3^3Fsg!s3$^i3_3Flv!s3$_i3`3Fws!s3$`i3a3Fm!s3%ai3b3Fm!sg%bi3c5Flook!s5$ci3d4Fstr!s4$di3e1F!s1$ei3f4HAS!#]#$fi3g2Q!#_k$g!#afDh2Q!#af$h!sREi2Q1!sR$i!#a@Dj2K!s~%j!sREk3Hhh!sS$k!sSEl2I!t#%l!sR=!{_&22!,yp$!#8i1!,{F%!sG%!}j$!,K<02!+vz63O1f2!s<$!%@1$S9O!sh$C!$#7$!'y52!$#L$9P!+yyQ3!,Zm<pfo!,K&+9O!'{,/9P!+yq:3!+yq6!$TY$?!s+$!~Q%>!s+$9!#e8=!+l`%!#e:$2!sd$212@i3m2L!z'%m!+`m'9feO!-?@&hQ!+zu,Q2<!+wS&9Q!v}0fO1!+s_'CQ1A!-?p$!#ZV'RO2!#c?&hQ9R!,:m$!&^<+!x\'h!x\7h!x\-h!x\'!#:7$2Cfh!tE$!x,3!s<%S9S!x-Rh!x-=ifh!+~x+0!x,1S!x,;h!x,7!wr$B!#f9<fgfgffQ!#f-0gg03b^!s8$7fgfOO4O4fPg03d=fgO1!#fD:gO4Q!,-t,fhfPQ1~fcfbO8Q!,-`$h!xZ'8Sfjfif1fg!#_,'fi!#_&7!#PM7!#^:3w!%gV4v!+>J-!+>i0!#]q~!$?7$4R!+;G+!#[Z~!+<+/50!#[RY!#[@:8f2f0!$[k$1f3O2Q!'=H$5\f6!'=1A!#Q/6!#ZE/1!#iF5k!#ff$k!#HY$T!#RB$9T!~D&kO!$f72!s9%9!sW%!s;%1F!s;%5O2!#Zq$!s{%!sQ$f1f2fLff!&]o+0132fefd!zb$!$`G<iO4Q1KfjfiQ2Q!ze$!#Lx>j!sT%kfjQ2Q!#Dt$!#3|+k!#3|6k!#3|,k!#K?:k!#M',flfkQ2Q!s_$!#L}=l!tX%nfmQ2Q!-9o%!#Lz&f!$^G6f!$ZV$9U!sJ-!t$8nO4S9VO2S9WO2S9X!td%ofnQ2Q!sk$!#Ln%!sh$9Xf<Q8TQ9UQ9Wfl!s@/V!#Lh+f0!#CPRn2MLpB213ni3o2D!#C[$oQ2>Q!#9#1g!#9#2g!ya-f0O!%{A$o!wl,!-R9%!+yO$!s6'}p-0Q9R!s9$C!,%5$!#8Z3!s<%S9Y!#8ZQf!#8Z<gff!#=b,R!#8[0Y!#8[:f!#=b;!#<j$n2002!&rX$01!%^10p2b!#Fm$!$#q$Bi3q3LZ!s9%!$6c$!#Tb9Q1KfbfaQ1L!#TV&ei3r3KMM!sb$ri3s3K!wy&si3t3Shl!t`$ti3u2S!s2%u!xf?!#C\$v2S!#D0$v!sR'11!sR;w2S!$me$w!sR?!#|2$x3PO!s_$3xi3y2P!s2%yi3z3Sf!tl%zi3{3Slz!s3${i3|3Swr!s3$|i3}3Ss!$&`$}i3~4Epb!s[%~i403EhspB0140i413Ew!s3%1i422CL!s2$2i431I!s1$3i441C!s1$!%&8+!$mz-:i456dp_cfgi466dp_invi477dp_calli485dp_wsi495dp_hsi4:6dp_pbli4;9dp_statusi4<7dp_wrapi4=5dp_lzi4>8dp_flushn:0!s#+!vU':114514614714814914:14;14<14=14>i4?!-s#$!v'%4?!,J~&!ss73114?1211!#:L%oi4@2HM!s_$@i4A3H!sl&Ai4B3Hlv!s3$Bi4C1G!s1$Ci4D4Hst!wL$4Di4E5H!#Lu$014Ei4F1D!s1$FpB012;i4G2M!xG$4Go").
Qed.

  (* [comment removed for export] *)
  Definition p1_front (s : deflate_state) : deflate_state :=
    let '(s, hash_head) :=
      if Z.leb MIN_MATCH (ds_lookahead s) then insert_string s (ds_strstart s) else (s, NIL) in
    if negb (Z.eqb hash_head NIL)
       && Z.leb (wrap32 (ds_strstart s - hash_head)) (ds_w_size s - MIN_LOOKAHEAD)
    then let '(s, ml) := longest_match s hash_head in set_match_length s ml
    else s.

  Lemma p1_spec_front : forall s, p1_spec s = dispatch_spec (p1_front s).
  Proof.
    intros s. unfold p1_spec, p1_front.
    destruct (if Z.leb MIN_MATCH (ds_lookahead s) then insert_string s (ds_strstart s) else (s, NIL)) as [s1 hh].
    destruct (negb (hh =? NIL) && (wrap32 (ds_strstart s1 - hh) <=? ds_w_size s1 - MIN_LOOKAHEAD)); [destruct (longest_match s1 hh)|]; reflexivity.
  Qed.

  Lemma p1_front_run : forall s, DRUN 3 0 true s -> 1 <= ds_lookahead s ->
    ds_strstart s + MIN_LOOKAHEAD <= 2 * ds_w_size s ->
    1 <= ds_level s <= 3 -> lz_strat s ->
    let s4 := p1_front s in
    DRUN 3 1 false s4 /\ lzf s s4 /\ ds_lookahead s4 = ds_lookahead s /\ ds_strstart s4 = ds_strstart s
    /\ ds_w_size s4 = ds_w_size s /\ ds_strm s4 = ds_strm s
    /\ (MIN_MATCH <= ds_match_length s4 ->
        1 <= ds_strstart s4 - ds_match_start s4 <= ds_w_size s4 - MIN_LOOKAHEAD /\ ds_match_length s4 <= ds_lookahead s4).
  Proof.
    intros s D Hlook Hstr Hlv Hst. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    pose proof (dcfg_sizes s C) as (Sw & Sh & Sl & Shl).
    assert (KML : MIN_LOOKAHEAD = 262) by reflexivity. assert (KMM : MIN_MATCH = 3) by reflexivity.
    unfold p1_front.
    destruct (Z.leb_spec MIN_MATCH (ds_lookahead s)) as [L3|L3].
    - pose proof (dinv_insert_string 3 true s C I L3) as INS. pose proof (dcfg_insert_string s (ds_strstart s) C) as C2.
      destruct (insert_string s (ds_strstart s)) as [s2 hh]. cbn [fst snd] in *.
      destruct INS as (I2 & Hhh & K2 & Q1 & Q2 & Q3 & HASH).
      assert (F : forall (f : deflate_state -> Z), (forall b a, kproj a = kproj b -> f a = f b) ->
                 (forall x a, f (set_head x a) = f x) -> (forall x a, f (set_prev x a) = f x) -> (forall x a, f (set_ins_h x a) = f x) -> f s2 = f s).
      { intros f E1 E2 E3 E4. rewrite <- (E1 _ _ K2), E2, E3, E4. reflexivity. }
      pose proof (F ds_strstart kp_strstart strstart_set_head strstart_set_prev strstart_set_ins_h) as Fstr.
      pose proof (F ds_lookahead kp_lookahead lookahead_set_head lookahead_set_prev lookahead_set_ins_h) as Flook.
      pose proof (F ds_match_length kp_match_length match_length_set_head match_length_set_prev match_length_set_ins_h) as Fml.
      pose proof (F ds_match_start kp_match_start match_start_set_head match_start_set_prev match_start_set_ins_h) as Fms.
      pose proof (F ds_w_size kp_w_size w_size_set_head w_size_set_prev w_size_set_ins_h) as Fws.
      pose proof (F ds_level kp_level level_set_head level_set_prev level_set_ins_h) as Flv.
      pose proof (F ds_strategy kp_strategy strategy_set_head strategy_set_prev strategy_set_ins_h) as Fsg.
      pose proof (F ds_prev_length kp_prev_length prev_length_set_head prev_length_set_prev prev_length_set_ins_h) as Fpl.
      assert (Fsm : ds_strm s2 = ds_strm s) by (pose proof (kp_strm _ _ K2) as X; rewrite strm_set_head, strm_set_prev, strm_set_ins_h in X; exact X).
      assert (LF2 : lzf s s2).
      { constructor; try assumption; try (apply F; [intros b a Hk | intros; reflexivity ..]);
          first [exact (kp_pending_out _ _ Hk) | exact (kp_w_size _ _ Hk) | exact (kp_hash_size _ _ Hk) | exact (kp_lit_bufsize _ _ Hk)
                | exact (kp_status _ _ Hk) | exact (kp_wrap _ _ Hk) | exact (kp_level _ _ Hk) | exact (kp_strategy _ _ Hk)
                | exact (kp_max_lazy_match _ _ Hk) | exact (kp_block_start _ _ Hk) | exact (kp_match_available _ _ Hk) ]. }
      assert (D2 : DRUN 3 1 true s2) by exact (drun_lzf _ _ _ _ _ _ _ _ D I2 C2 LF2).
      assert (PL2 : ds_prev_length s2 = 0 \/ ds_prev_length s2 = 2) by (rewrite Fpl; exact (di_fastpl _ _ _ _ I Hlv Hst)).
      assert (ML2 : ds_match_length s2 < 3) by (rewrite Fml; exact (di_fast _ _ _ _ I eq_refl Hlv Hst)).
      destruct (negb (hh =? NIL) && (wrap32 (ds_strstart s2 - hh) <=? ds_w_size s2 - MIN_LOOKAHEAD)) eqn:EC.
      + apply Bool.andb_true_iff in EC as [EC1 EC2]. apply Bool.negb_true_iff in EC1. apply Z.eqb_neq in EC1. apply Z.leb_le in EC2. unfold NIL in EC1.
        destruct (HASH Slz) as (Ins & Ihh & CH). specialize (Ihh EC1).
        pose proof (proj1 CH hh Ihh) as Rhh.
        rewrite Fstr, Fws in EC2. rewrite wrap32_id in EC2 by lia.
        destruct (lm_run 3 1 true s2 hh Ins C2 I2 ltac:(rewrite Flv; exact Slz) Ihh EC1 ltac:(rewrite Fstr, Fws; exact CH) ltac:(rewrite Fstr, Fws; exact EC2) Hhh
                    ltac:(rewrite Fstr, Fws; exact Hstr) ltac:(lia)) as [PRE POST].
        destruct (longest_match s2 hh) as [s3 ml]. destruct POST as (v & Es3 & Hv & M1 & M2 & M3 & Alt).
        rewrite Flook in M1, M3.
        assert (I3 : dinvR 3 1 true s3).
        { rewrite Es3. apply dinv_set_match_start; [exact I2 | exact Hv | rewrite Flv; intros _ A; lia]. }
        assert (C3 : dcfg s3) by (rewrite Es3; apply dcfg_set_match_start; exact C2).
        assert (I4 : dinvR 3 1 false (set_match_length s3 ml)).
        { apply (dinv_set_match_length 3 1 true false s3 _ I3).
          - unfold MAX_MATCH in *. lia.
          - intros X; discriminate X.
          - intros X; discriminate X.
          - rewrite Es3. dsr. rewrite Flv. intros A. lia. }
        assert (C4 : dcfg (set_match_length s3 ml)) by (apply dcfg_set_match_length; exact C3).
        assert (LF4 : lzf s (set_match_length s3 ml)) by (eapply lzf_trans; [exact LF2 | rewrite Es3; constructor; dsr; reflexivity]).
        assert (D4 : DRUN 3 1 false (set_match_length s3 ml)) by exact (drun_lzf _ _ _ _ _ _ _ _ D I4 C4 LF4).
        cbv zeta. split; [exact D4|]. split; [exact LF4|]. rewrite Es3. dsr. rewrite Flook, Fstr, Fws, Fsm.
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        intros Hm. destruct Alt as [[_ Bad] | [A B]]; [lia|]. lia.
      + assert (D2' : DRUN 3 1 false s2) by exact (drun_lzf _ _ _ _ _ _ _ _ D (dinv_fz_weaken _ _ _ I2) C2 LF2).
        cbv zeta. split; [exact D2'|]. split; [exact LF2|]. rewrite Flook, Fstr, Fws, Fsm, Fml.
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros Hm. exfalso. lia.
    - cbn [fst snd]. replace (negb (NIL =? NIL) && (wrap32 (ds_strstart s - NIL) <=? ds_w_size s - MIN_LOOKAHEAD)) with false by reflexivity.
      assert (D' : DRUN 3 1 false s) by exact (drun_lzf _ _ _ _ _ _ _ _ D (dinv_fz_weaken _ _ _ (dinv_hb01 _ _ _ I)) C (lzf_refl s)).
      pose proof (di_fast _ _ _ _ I eq_refl Hlv Hst) as ML.
      cbv zeta. split; [exact D'|]. split; [exact (lzf_refl s)|]. repeat (split; [reflexivity|]). intros Hm. exfalso. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma drun_dwin : forall rm fz s, DRUN rm 0 fz s -> dwin rm fz ws hs ILEN s.
  Proof.
    intros rm fz s [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0]. destruct CL. constructor; try assumption.
  Qed.
  Lemma dwin_drun : forall rm fz s s', DRUN rm 0 fz s -> dwin rm fz ws hs ILEN s' -> fwzap s' = fwzap s -> DRUN rm 0 fz s'.
  Proof.
    intros rm fz s s' [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0] W Z.
    destruct W as [C' I' Ews' Ehs' Wr' Lz' Il' Il32' Ni' Ai' In' Ti' Ad' Ad1'].
    pose proof (fw_pending _ _ Z) as E1. pose proof (fw_pending_out _ _ Z) as E2. pose proof (fw_status _ _ Z) as E3.
    pose proof (fw_lit_bufsize _ _ Z) as E4. pose proof (fw_level _ _ Z) as E5.
    pose proof (fw_cs_out_rev _ _ Z) as S1. pose proof (fw_cs_avail_out _ _ Z) as S2. pose proof (fw_cs_total_out _ _ Z) as S3.
    pose proof (fw_cs_data_type _ _ Z) as S4.
    split; [| rewrite E1; exact P0 | rewrite E2; exact PO0].
    constructor; try assumption; rewrite ?E3, ?E4, ?S2, ?E1, ?E2; try assumption.
    destruct CL; constructor; rewrite ?S1, ?S2, ?S3, ?S4; try assumption.
  Qed.

  (* [comment removed for export] *)
  Lemma trip_run : forall s, DRUN 3 0 true s -> 1 <= ds_level s <= 3 -> lz_strat s ->
    fast_trip_ok ws hs PBL OCAP s flush /\ LZPOST (lzm s) s (deflate_fast_body s flush).
  Proof.
    intros s D Hlv Hst. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    assert (KML : MIN_LOOKAHEAD = 262) by reflexivity.
    pose proof (dinv_lzw 3 0 true s ltac:(lia) C I) as LZ0.
    pose proof (di_look _ _ _ _ I) as L0. pose proof (di_sl _ _ _ _ I) as SL0. pose proof (dcfg_sizes s C) as (Sw & _).
    unfold fast_trip_ok. rewrite deflate_fast_body_eq.
    destruct (Z.ltb_spec (ds_lookahead s) MIN_LOOKAHEAD) as [Hl|Hl].
    - pose proof (drun_dwin _ _ _ D) as W.
      pose proof (dwin_fw_wf _ _ _ _ _ _ W) as WF.
      destruct (fw_run _ _ _ _ _ _ W Hl) as (W1 & Z1 & L1 & CONS & EX & ST1 & BS1 & MS1 & NI1 & NB1).
      remember (fill_window s) as s1 eqn:Es1.
      pose proof (dwin_drun _ _ _ _ D W1 Z1) as D1. pose proof D1 as [[C1 I1 _ _ _ _ _ _ _ _] _ _].
      pose proof (dinv_lzw 3 0 true s1 ltac:(lia) C1 I1) as LZ1.
      pose proof (dw_ws _ _ _ _ _ _ W1) as Ews1. pose proof (di_look _ _ _ _ I1) as L1'.
      assert (P1 : ds_lookahead s1 <> 0 -> p1_ok ws PBL OCAP s1 /\ LZPOST (lzm s) s1 (p1_spec s1)).
      { intros E0. apply (p1_run (lzm s) s1 D1); try lia.
        - rewrite (fw_level _ _ Z1). exact Hlv.
        - unfold lz_strat. rewrite (fw_strategy _ _ Z1). exact Hst.
        - unfold lzm in *. lia. }
      split.
      + split; [exact LZ0|]. split; [exact WF|]. split; [exact LZ1|].
        destruct ((ds_lookahead s1 <? MIN_LOOKAHEAD) && (flush =? Z_NO_FLUSH)); [exact Logic.I|].
        destruct (Z.eqb_spec (ds_lookahead s1) 0) as [E0|E0]; [exact Logic.I|]. exact (proj1 (P1 E0)).
      + assert (LS1 : ds_level s1 = ds_level s /\ ds_strategy s1 = ds_strategy s) by (split; [exact (fw_level _ _ Z1) | exact (fw_strategy _ _ Z1)]).
        cbv zeta. destruct (Z.ltb_spec (ds_lookahead s1) MIN_LOOKAHEAD) as [Hl1|Hl1]; destruct (Z.eqb_spec flush Z_NO_FLUSH) as [F0|F0]; cbn [andb].
        1: { unfold LZPOST; cbv beta iota. split; [exact LS1|]. split; [reflexivity|]. split; [exact (drun_dpost _ D1)|].
             right; split; [destruct EX as [X|X]; [exact X | exfalso; clear -X Hl1 KML; lia] | exact F0]. }
        all: destruct (Z.eqb_spec (ds_lookahead s1) 0) as [E0|E0]; [unfold LZPOST; cbv beta iota; split; [exact LS1|]; split; [exact D1|]; split; [exact E0 | first [exact F0 | exfalso; clear -E0 Hl1 KML; lia]]|].
        all: pose proof (proj2 (P1 E0)) as X; revert X; unfold LZPOST; destruct (p1_spec s1) as [sx ox]; rewrite (proj1 LS1), (proj2 LS1); intros X; exact X.
    - destruct (p1_run (lzm s) s D ltac:(lia) ltac:(lia) ltac:(left; lia) Hlv Hst ltac:(lia)) as [OK PQ].
      split; [| exact PQ]. split; [exact LZ0 | exact OK].
  Qed.

  (* [comment removed for export] *)
  Definition BPOST (s0 s' : deflate_state) (bs : block_state) : Prop :=
    DPOST s' /\ ds_level s' = ds_level s0 /\ ds_strategy s' = ds_strategy s0
    /\ match bs with
       | need_more => NMPROG s'
       | block_done => DRUN 3 0 true s' /\ ds_sym_next s' = 0 /\ ds_lookahead s' = 0 /\ flush <> Z_FINISH /\ ds_match_available s' = 0 /\ flush <> Z_NO_FLUSH
       | finish_started => ds_lookahead s' = 0 /\ flush = Z_FINISH /\ ds_sym_next s' = 0 /\ cs_avail_out (ds_strm s') = 0
       | finish_done => DRUN 3 0 true s' /\ ds_sym_next s' = 0 /\ ds_lookahead s' = 0 /\ flush = Z_FINISH /\ ds_match_available s' = 0
       end.

  (* [comment removed for export] *)
  Lemma loop_run : forall n s, DRUN 3 0 true s -> 1 <= ds_level s <= 3 -> lz_strat s -> lzm s < Z.of_nat n ->
    fast_loop_ok ws hs PBL OCAP n s flush
    /\ let '(s', r) := deflate_fast_loop n s flush in
       ds_level s' = ds_level s /\ ds_strategy s' = ds_strategy s
       /\ match r with None => DRUN 3 0 true s' /\ ds_lookahead s' = 0 /\ flush <> Z_NO_FLUSH | Some bs => bs = need_more /\ DPOST s' /\ NMPROG s' end.
  Proof.
    induction n as [|n IH]; intros s D Hlv Hst HM.
    { exfalso. unfold lzm in HM. pose proof (di_look _ _ _ _ (dp_inv _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))).
      pose proof (dc_ai _ _ _ _ (dp_call _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))). cbn in HM. lia. }
    cbn [fast_loop_ok]. rewrite deflate_fast_loop_step.
    destruct (trip_run s D Hlv Hst) as [TOK TP].
    destruct (deflate_fast_body s flush) as [s1 o]. destruct TP as [[EL ES] TP].
    destruct o as [| |bs].
    - destruct TP as [D1 M1].
      destruct (IH s1 D1 ltac:(rewrite EL; exact Hlv) ltac:(unfold lz_strat; rewrite ES; exact Hst) ltac:(rewrite Nat2Z.inj_succ in HM; lia)) as [LOK LP].
      split; [split; [exact TOK | exact LOK]|].
      destruct (deflate_fast_loop n s1 flush) as [s' r]. destruct LP as (EL' & ES' & LP). split; [congruence|]. split; [congruence|]. exact LP.
    - split; [split; [exact TOK | exact Logic.I]|]. split; [exact EL|]. split; [exact ES|]. exact TP.
    - split; [split; [exact TOK | exact Logic.I]|]. split; [exact EL|]. split; [exact ES|]. exact TP.
  Qed.

  (* [comment removed for export] *)
  Lemma drun_room : forall rm rm' hb fz s, DRUN rm hb fz s -> ds_sym_next s + rm' <= ds_sym_end s -> DRUN rm' hb fz s.
  Proof.
    intros rm rm' hb fz s [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0] R.
    split; [| exact P0 | exact PO0]. constructor; try assumption. destruct I; constructor; try assumption.
  Qed.

  Lemma tailv_run : forall rm s v, 0 <= rm -> DRUN rm 0 true s -> ds_lookahead s = 0 -> 0 <= v <= ds_strstart s ->
    ds_match_available s = 0 -> flush <> Z_NO_FLUSH ->
    (lzw s
     /\ let s1 := set_insert s v in
        - 2 ^ 63 <= ds_block_start s1 < 2 ^ 63
        /\ if Z.eqb flush Z_FINISH then fbo_ok ws PBL OCAP s1 1 else (ds_sym_next s1 <> 0 -> fbo_ok ws PBL OCAP s1 0))
    /\ let '(s', bs) := (let s1 := set_insert s v in deflate_tail s1 flush) in
       BPOST s s' bs.
  Proof.
    intros rm s v Hrm D Hlook Hv Hma HNF. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    unfold deflate_tail. cbv zeta.
    assert (I1 : dinvR rm 0 true (set_insert s v)) by (apply dinv_set_insert; [exact I | exact Hv]).
    assert (C1 : dcfg (set_insert s v)) by (apply dcfg_set_insert; exact C).
    assert (D1 : DRUN rm 0 true (set_insert s v)).
    { eapply drun_lzf; [exact D | exact I1 | exact C1 | constructor; dsr; reflexivity]. }
    remember (set_insert s v) as s1 eqn:Es1.
    assert (LZ1 : lzw s1) by exact (dinv_lzw rm 0 true s1 Hrm C1 I1). assert (LZ0 : lzw s) by exact (dinv_lzw rm 0 true s Hrm C I).
    assert (L1 : ds_lookahead s1 = 0) by (subst s1; dsr; exact Hlook).
    assert (MA1 : ds_match_available s1 = 0) by (subst s1; dsr; exact Hma).
    assert (LV1 : ds_level s1 = ds_level s /\ ds_strategy s1 = ds_strategy s) by (subst s1; dsr; split; reflexivity). pose proof LV1 as [LVa LVb].
    assert (BS1 : - 2 ^ 63 <= ds_block_start s1 < 2 ^ 63).
    { pose proof (drun_span rm 0 true _ _ _ _ _ _ s1 Hrm (dr_post _ _ _ _ _ _ _ _ _ _ D1)) as (R & RS & _). lia. }
    unfold flush_block.
    destruct (Z.eqb_spec flush Z_FINISH) as [HF|HF].
    - destruct (fbo_run ws hs PBL ILEN OCAP tot0 TS TR HPBL rm 0 true s1 1 Hrm D1 ltac:(right; reflexivity)) as (OK & P & SN & BS & FR). cbv zeta in P. cbv zeta in FR.
      split; [split; [exact LZ0|]; split; [exact BS1 | exact OK]|].
      remember (flush_block_only s1 1) as s2 eqn:Es2.
      pose proof (ff_lookahead _ _ FR) as L2. pose proof (ff_level _ _ FR) as EL2. pose proof (ff_strategy _ _ FR) as ES2.
      pose proof (ff_match_available _ _ FR) as MA2.
      destruct (Z.eqb_spec (cs_avail_out (ds_strm s2)) 0) as [A|A]; cbn -[DPOST DRUN Z_FINISH].
      + (* zlib 1.4 (            ,           ): no room left gives finish_started only if pending <> 0 or wrap <> 0;
           otherwise finish_done, whose DRUN takes pending_out = 0 from DeflInvFbo.pout_fbo_zero *)
        lazymatch goal with |- context [if ?c then (s2, finish_started) else (s2, finish_done)] => destruct c eqn:PW end;
          cbn -[DPOST DRUN Z_FINISH].
        * split; [exact P|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [exact HF|]. split; [exact SN | exact A].
        * assert (PW1 : ds_pending s2 = 0).
          { (* PW's condition is whatever cbn left of `negb (pending =? 0) || negb (wrap =? 0)`: case on pending itself *)
            revert PW. destruct (ds_pending s2) as [|p|p]; intros PW; [reflexivity| |]; cbn in PW; discriminate PW. }
          pose proof (dr_pout _ _ _ _ _ _ _ _ _ _ D1) as PO1.
          assert (PO2 : ds_pending_out s2 = 0) by (rewrite Es2 in PW1 |- *; exact (pout_fbo_zero s1 1 PO1 PW1)).
          split; [exact P|]. split; [congruence|]. split; [congruence|].
          split; [split; [exact P | exact PW1 | exact PO2]|]. split; [exact SN|]. split; [congruence|]. split; [exact HF | congruence].
      + split; [exact P|]. split; [congruence|]. split; [congruence|].
        split; [split; [exact P | ..]; apply (dp_flush _ _ _ _ _ _ _ _ _ _ P); exact A|]. split; [exact SN|]. split; [congruence|]. split; [exact HF | congruence].
    - destruct (Z.eqb_spec (ds_sym_next s1) 0) as [Z0|Z0]; cbn -[DPOST DRUN Z_FINISH].
      + split; [split; [exact LZ0|]; split; [exact BS1 | intros X; exfalso; exact (X Z0)]|].
        assert (D1' : DRUN 3 0 true s1) by (apply (drun_room rm 3 0 true s1 D1); rewrite Z0, (cf_symend _ C1); pose proof (dcfg_sizes s1 C1); lia).
        split; [exact (drun_dpost _ D1')|]. split; [exact (proj1 LV1)|]. split; [exact (proj2 LV1)|].
        split; [exact D1'|]. split; [exact Z0|]. split; [exact L1|]. split; [exact HF|]. split; [exact MA1 | exact HNF].
      + destruct (fbo_run ws hs PBL ILEN OCAP tot0 TS TR HPBL rm 0 true s1 0 Hrm D1 ltac:(left; reflexivity)) as (OK & P & SN & BS & FR). cbv zeta in P. cbv zeta in FR.
        split; [split; [exact LZ0|]; split; [exact BS1 | intros _; exact OK]|].
        remember (flush_block_only s1 0) as s2 eqn:Es2.
        pose proof (ff_lookahead _ _ FR) as L2. pose proof (ff_level _ _ FR) as EL2. pose proof (ff_strategy _ _ FR) as ES2.
        pose proof (ff_match_available _ _ FR) as MA2.
        destruct (Z.eqb_spec (cs_avail_out (ds_strm s2)) 0) as [A|A]; cbn -[DPOST DRUN Z_FINISH].
        * split; [exact P|]. split; [congruence|]. split; [congruence | left; exact A].
        * split; [exact P|]. split; [congruence|]. split; [congruence|].
          split; [split; [exact P | ..]; apply (dp_flush _ _ _ _ _ _ _ _ _ _ P); exact A|]. split; [exact SN|]. split; [congruence|]. split; [exact HF|]. split; [congruence | exact HNF].
  Qed.

  Lemma tail_run : forall rm s, 0 <= rm -> DRUN rm 0 true s -> ds_lookahead s = 0 -> ds_match_available s = 0 -> flush <> Z_NO_FLUSH ->
    tail_ok ws PBL OCAP s flush
    /\ let '(s', bs) := (let s1 := set_insert s (if ds_strstart s <? MIN_MATCH - 1 then ds_strstart s else MIN_MATCH - 1) in deflate_tail s1 flush) in
       BPOST s s' bs.
  Proof.
    intros rm s Hrm D Hlook Hma HNF. unfold tail_ok. apply (tailv_run rm s _ Hrm D Hlook); [| exact Hma | exact HNF].
    pose proof (di_str _ _ _ _ (dp_inv _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))).
    unfold MIN_MATCH. destruct (Z.ltb_spec (ds_strstart s) (3 - 1)); lia.
  Qed.

  (* [comment removed for export] *)
  Theorem fast_run : forall s, DRUN 3 0 true s -> 1 <= ds_level s <= 3 -> lz_strat s ->
    fast_ok ws hs PBL OCAP s flush
    /\ let '(s', bs) := deflate_fast s flush in BPOST s s' bs.
  Proof.
    intros s D Hlv Hst. unfold fast_ok, deflate_fast.
    pose proof D as [[C I CL _ _ _ _ _ _ _] _ _].
    destruct (loop_run (lz_fuel s) s D Hlv Hst) as [LOK LP].
    { unfold lz_fuel, lzm. pose proof (di_look _ _ _ _ I). pose proof (dc_ai _ _ _ _ CL). rewrite Z2Nat.id by lia. lia. }
    assert (MA : forall s1, DRUN 3 0 true s1 -> ds_level s1 = ds_level s -> ds_match_available s1 = 0).
    { intros s1 D1 EL. pose proof (di_maslow _ _ _ _ (dp_inv _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D1))) as X.
      destruct (Z.eq_dec (ds_match_available s1) 0) as [E|E]; [exact E | exfalso; pose proof (X E) as [Y _]; rewrite EL in Y; lia]. }
    split; [split; [exact LOK|]|]; destruct (deflate_fast_loop (lz_fuel s) s flush) as [s1 r]; destruct LP as (EL & ES & LP).
    - destruct r as [bs|]; [exact Logic.I|]. destruct LP as (D1 & L1 & NF). exact (proj1 (tail_run 3 s1 ltac:(lia) D1 L1 (MA s1 D1 EL) NF)).
    - destruct r as [bs|].
      + destruct LP as (-> & P & NM). split; [exact P|]. split; [exact EL|]. split; [exact ES | exact NM].
      + destruct LP as (D1 & L1 & NF). pose proof (proj2 (tail_run 3 s1 ltac:(lia) D1 L1 (MA s1 D1 EL) NF)) as TP. cbv zeta in TP.
        match goal with |- let '(s', bs) := ?X in _ => destruct X as [s' bs] end.
        destruct TP as (P & EL' & ES' & R). split; [exact P|]. split; [congruence|]. split; [congruence | exact R].
  Qed.
End FAST.
