(*              (Part D, F0b,           ): the deflate run instance's SAFE at a covered call, part B: the block
   function's SAFE at X4g from the five arm bridges (stored: DeflStored6u_C; fast:        's DeflFast6u_B; slow:
   DeflInst6u; huff / rle: ZdSafeHuffU / ZdSafeRleU), the block_done stage (DeflInvCore.bd_inv), the trailer, and the
   assembly into        's DeflInst6x.SAFEG6x at the run state (safe0_of). Covered calls as in ZdSafe0aU, plus no RANK
   case (       's RANK branch covers it). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel DeflateLz
  DeflateBlk Deflate RefFlushPend1 RefDeflateEnd1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr4 RefDeflateHdr5
  RefDeflateTrl1 RefDeflMidOk RefDeflateRel DeflateInv DeflInvCore FB6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require DeflInvMain.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S Require DeflSlow6_1_free Defl6_5_free Defl6_6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6U Require Import Defl6g_M Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Defl6x_T. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Defl6x_T0. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6U Require Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Defl6u_E8M. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require DeflInst6x. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require DeflStored6u_C. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require DeflFast6u_B. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require DeflInst6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6U Require RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdSafeHuffU ZdSafeRleU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require Import ZdSafe0aU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdSafe0bU () := KReplay.lz_vm "##u]I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel8GzHeader9gz_h!s0$00!t#g;DeflInvCore5dcore00C!s~V4D17b3D6U:!sw%st6x7SAFEG6x!tvg!s}$ateInv4dcfg!uti!s|-5dinvR00K47Corelib7Numbers7BinNums1Z02!sD=8positive01!sKG3!t6@!si-4Init9Datatypes4bool01!ustcall00I!tE15Logic2eq!s@/!t}6!yHX!t]3<!t]&State9ds_w_size!t%t<ds_hash!t+%56Stdlib6ZArith6BinInt1Z3mul!tIt>ds_lit_bufsize!y>G2C;!}CZ2DU2Zd9ZdSafe0bU9dsafe6h_YC9!syU3D6U8Defl6g_M:strat_safe!#32j5STS6x!stlFA!stoSL!stoHU!stoR!tj$!y;k8csafe_of!y:ah_M7!z,&C!#:Cq<dcore_basics!#4^73and00!~8<2l!~T>pow!~TtCds_pending_buf!#5+k6ZIface7arr_len!#4\w!u--!t-t:!t-,!u2~g_out!x_=add!tKt;ds_bi_valid!#;`wbi!wW$!{H=t!uJucs_avail_i!z$u7ds_strm!yyucs_next!u'w<!v0+out!~-ozlength!v'xout_rev!y5xtota!y5x8cs_adler!#GZ?3!zUxwrap!t#t=ds_last_flush!#4-wstrstar!~gu<ds_lookahea!#54t8ds_level!v3{ategyK!#>u;1I!#A-XS@DeflSlow6_1_free3DWF!#SQa9Defl6x_T05hcase!#Br`x_G!#Br%x!tdj4hpreC!vj8not!t3`:!t3$u_E8M8!u'%uh!#Fck;DWF_of_dcfg!#<3;>pow_pos_nonneg!#E@74True!#EA=:pow!sf&K!#S`:1I!#UA::comparison!t2>7!sL%e!#V0<list02I4!sg&9micromega:ZM!s1';!s|%!vt$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!wa=!sF%!vF76VarMap1t03!sD@1!sD@!wt7!sD,!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|35!sJF3!sJF4K!ulL!te77EnvRing5PExpr!t@8!sI2!{eE3Op2!z$?!vb$!t[F1!t8I3!t8<6option!u%K5!taE7!#Bn=N02!ym<8B!wK&!sH6!}b-CZ!sT$Checker_sou!zJ?bool!{18!sx-=!sx0!sR6!|r&4find!#<\c5hsta!#B_t9ds_status!#J@tGZIP_STATE!u,xgzhead!#>p79False_in!#E&W!#=x0aU7!v?%Y!#iF8or!#4c7!#:+74!{m>3Pol!#55G6!vlg!#ku,9cf!vj'!#X#;opp!#`Rc8rank_err!#nMA2!#32D6".
Local Open Scope Z_scope.

Unset Lia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma DWF_of_dcfg : forall s, dcfg s -> 0 <= cs_avail_out (ds_strm s) < 2 ^ 32 -> DeflSlow6_1_free.DWF s.
Proof.
  intros s C AO. pose proof (dcfg_sizes s C) as (Sw & Sh & Sl & Shl).
  constructor; [exact (cf_wl _ C) | exact (cf_pl _ C) | exact (cf_hl _ C) | exact (cf_bl _ C) | lia | lia | lia | exact AO].
Qed.

(* the stage lemmas take a state X of their own (ZB: dcore with nothing pending, so gzhead 0 by dcfg); every section
   lemma takes every section variable *)
Set Default Proof Using "All".
Section S.
Variables (ws hs PBL ILEN OCAP tot0 : Z).
Hypothesis HPBL : 512 <= PBL.
Hypothesis HOCAP : OCAP < 2 ^ 31.
Variable f : Z.
Hypothesis Hf : 0 <= f <= 5.

Lemma Hf16 : 0 <= f < 16. Proof. lia. Qed.

(** the block function's SAFE, by strategy, from the run invariant *)
Lemma csafe_of : forall X, ZB ws hs PBL ILEN OCAP tot0 X -> ds_status X = BUSY_STATE ->
  strat_safe DeflInst6x.STS6x DeflInst6x.FAS6x DeflInst6x.SLS6x DeflInst6x.HUS6x DeflInst6x.RLS6x X f.
Proof.
  intros X (D & P0 & PO0) SB.
  pose proof D as [C I CL Ews Ehs Epbl].
  pose proof (dcore_basics _ _ _ _ _ _ HPBL X D) as BB.
  assert (DW : DeflSlow6_1_free.DWF X) by (apply DWF_of_dcfg; [exact C | lia]).
  assert (W0 : 0 <= ds_wrap X).
  { destruct (Z_lt_le_dec (ds_wrap X) 0) as [L|L]; [| exact L].
    exfalso. pose proof (proj1 (di_negwrap _ _ _ _ I L)) as E. rewrite SB in E. discriminate E. }
  assert (RW : RbWrap6u.rb_wrap (ds_wrap X)) by (unfold RbWrap6u.rb_wrap; lia).
  unfold strat_safe.
  destruct (Z.eqb_spec (ds_level X) 0) as [L0|L0]; cbv beta iota.
  - split; [exact DW|].
    exact (DeflStored6u_C.stored_safe6u_of_dsr0 _ _ _ _ _ _ X f (dcore_dsr0 _ _ _ _ _ _ X D P0 PO0 SB L0) Hf
             ltac:(lia)).
  - pose proof (dcore_drun _ _ _ _ _ _ X D P0 PO0 SB L0) as DR.
    destruct (Z.eqb_spec (ds_strategy X) Z_HUFFMAN_ONLY) as [SH|SH]; cbv beta iota.
    + split; [exact DW|]. exact (ZdSafeHuffU.huff_safe6u_of_drun _ _ _ _ _ _ HPBL f X DR SH Ews Ehs).
    + destruct (Z.eqb_spec (ds_strategy X) Z_RLE) as [SR|SR]; cbv beta iota.
      * split; [exact DW|]. exact (ZdSafeRleU.rle_safe6u_of_drun _ _ _ _ _ _ HPBL f Hf X DR SR Ews Ehs).
      * assert (LZ : lz_strat X) by (split; assumption).
        destruct (Z.leb_spec (ds_level X) 3) as [L3|L3]; cbv beta iota.
        -- split; [exact DW|].
           exact (DeflFast6u_B.fast_safe6u_of_drun _ _ _ _ _ _ HPBL f Hf X DR ltac:(lia) LZ RW Ews Ehs).
        -- split; [exact DW|].
           exact (DeflInst6u.slow_safe6u_of_drun _ _ _ _ _ _ HPBL f Hf X DR ltac:(lia) LZ RW Ews Ehs).
Qed.

(** the block_done stage: Defl6h_M.bd_stg is DeflInvCore.bd_inv's state *)
Lemma bd_facts : forall X, ZB ws hs PBL ILEN OCAP tot0 X -> ds_status X = BUSY_STATE -> ds_sym_next X = 0 ->
  ds_lookahead X = 0 -> ds_match_available X = 0 ->
  fp_pre6 PBL (bd_stg f X) /\ 0 <= cs_avail_out (ds_strm (flush_pending (bd_stg f X))) < 2 ^ 31.
Proof.
  intros X Z SB SN L0 MA.
  assert (P17 : PBL <= 2 ^ 17) by (pose proof (dcore_basics _ _ _ _ _ _ HPBL X (proj1 Z)) as BB; lia).
  destruct (bd_inv _ _ _ _ _ _ HPBL f X Z SB SN L0 MA) as (BOK & D2 & _).
  destruct BOK as (_ & _ & _ & FPS).
  revert FPS D2. unfold bd_stg, Defl6_M_free.bd_st, Z_PARTIAL_FLUSH, Z_BLOCK, Z_FULL_FLUSH. cbv zeta.
  destruct (f =? 1); [| destruct (f =? 5); cbn [negb]; [| destruct (f =? 3)]];
    intros (FP & _) D2; (split; [exact (fp_pre6_of_ok PBL OCAP _ HOCAP P17 FP)
                                | pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D2) as BB; lia]).
Qed.

(** the trailer: Defl6h_M.trl_stg and the flush after it, at a FINISH_STATE state with nothing pending *)
Lemma trl_facts : forall X, ZB ws hs PBL ILEN OCAP tot0 X -> ds_status X = FINISH_STATE -> 0 < ds_wrap X ->
  fp_pre6 PBL (trl_stg X) /\ ds_wrap (flush_pending (trl_stg X)) = ds_wrap X
  /\ 0 <= ds_pending (flush_pending (trl_stg X)) < 2 ^ 63.
Proof.
  intros X (D & P0 & PO0) SF W.
  pose proof D as [C I CL Ews Ehs Epbl].
  pose proof (dcore_basics _ _ _ _ _ _ HPBL X D) as BB.
  assert (P17 : PBL <= 2 ^ 17) by lia.
  pose proof (proj2 (di_finlook _ _ _ _ I SF)) as SN.
  assert (NI0 : ds_status X <> INIT_STATE) by (rewrite SF; discriminate).
  assert (NG0 : ds_status X <> GZIP_STATE) by (rewrite SF; discriminate).
  assert (TR : forall cs, zlength cs <= 8 -> trl_stg X = fold_left put_byte cs X ->
    fp_pre6 PBL (trl_stg X) /\ ds_wrap (flush_pending (trl_stg X)) = ds_wrap X
    /\ 0 <= ds_pending (flush_pending (trl_stg X)) < 2 ^ 63).
  { intros cs L E. rewrite E.
    destruct (dcore_put_bytes _ _ _ _ _ _ HPBL cs X D SN NI0 NG0 ltac:(rewrite P0, PO0; pose proof (Zle_0_nat (length cs)); unfold zlength in *; lia))
      as (D1 & P1 & V1 & PO1 & SN1 & ST1 & SM1 & W1).
    cbv zeta in D1, P1, V1, PO1, SN1, ST1, SM1, W1.
    split; [exact (fp_pre6_of_ok PBL OCAP _ HOCAP P17 (dcore_fp_ok _ _ _ _ _ _ HPBL _ D1))|].
    destruct (dcore_fp _ _ _ _ _ _ HPBL _ D1 SN1 ltac:(rewrite ST1; exact NI0) ltac:(rewrite ST1; exact NG0))
      as (D2 & _ & _ & _ & _ & _ & W2 & _).
    pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D2) as BB2.
    split; [rewrite W2; exact W1 | lia]. }
  destruct (Z.eqb_spec (ds_wrap X) 2) as [W2|W2].
  - apply (TR [cs_adler (ds_strm X); cs_adler (ds_strm X) / 2 ^ 8; cs_adler (ds_strm X) / 2 ^ 16;
               cs_adler (ds_strm X) / 2 ^ 24; cs_total_in (ds_strm X); cs_total_in (ds_strm X) / 2 ^ 8;
               cs_total_in (ds_strm X) / 2 ^ 16; cs_total_in (ds_strm X) / 2 ^ 24]); [unfold zlength; simpl length; lia|].
    unfold trl_stg. rewrite (proj2 (Z.eqb_eq _ _) W2). reflexivity.
  - apply (TR [cs_adler (ds_strm X) / 2 ^ 24; cs_adler (ds_strm X) / 2 ^ 16; cs_adler (ds_strm X) / 2 ^ 8;
               cs_adler (ds_strm X)]); [unfold zlength; simpl length; lia|].
    unfold trl_stg. rewrite (proj2 (Z.eqb_neq _ _) W2), <- (Defl6_M_free.trl_st_eq X). reflexivity.
Qed.

End S.

Section B.
Variables (ws hs PBL ILEN OCAP tot0 : Z).
Hypothesis HPBL : 512 <= PBL.
Hypothesis HOCAP : OCAP < 2 ^ 31.
Variable f : Z.
Hypothesis Hf : 0 <= f <= 5.
Variable Y : deflate_state.
Hypothesis DY : dcore ws hs PBL ILEN OCAP tot0 Y.
Hypothesis AO : 0 < cs_avail_out (ds_strm Y).
Hypothesis AI : cs_avail_in (ds_strm Y) < 2 ^ 31.
Hypothesis NI : cs_next_in (ds_strm Y) = 0.
Hypothesis F666 : ds_status Y = FINISH_STATE -> f = Z_FINISH /\ cs_avail_in (ds_strm Y) = 0.
(*         the block function's SAFE is a parameter, so U (csafe_of) and P (ZdSafe0bP) share this proof *)
Variable CSAFE : deflate_state -> Z -> Prop.
Hypothesis CS : forall X, ZB ws hs PBL ILEN OCAP tot0 X -> ds_status X = BUSY_STATE -> CSAFE X f.

Lemma P17 : PBL <= 2 ^ 17.
Proof. exact (pbl17 ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666). Qed.

(** the front of dsafe6h and the five clauses after it, at the run state (unit-d,            no P0IG; the header and
    X4g clauses are asked past the entry flush, G3) *)
Theorem dsafe6h_Y : dsafe6h CSAFE Y f.
Proof.
  pose proof DY as [CY IY CLY WsY HsY PbY].
  pose proof (dcore_basics _ _ _ _ _ _ HPBL Y DY) as BB.
  pose proof P17 as HP17.
  destruct (X3_facts ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666)
    as (D3 & S3 & Ai3 & Ao3 & Lk3 & E3 & Z3).
  pose proof (X4_facts ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666) as X4F.
  pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D3) as BB3.
  unfold dsafe6h. cbv zeta. rewrite PbY.
  split; [exact (dliveh_Y ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666)|].
  split.
  { intros P. destruct (pend_front ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666 P)
      as (D2 & _ & St2 & Ai2 & Ao2 & _ & FP).
    pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D2) as BB2. pose proof (dcore_status_range _ _ _ _ _ _ _ D2) as SR2.
    split; [exact FP|]. split; [lia|]. split; [lia|]. split; [exact St2 | exact Ai2]. }
  split.
  { split.
    - intros G E W.
      destruct (hdr42 ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666 G E W) as (FP & Pd & St & _).
      split; [lia|]. split; [exact FP|]. split; [exact Pd | exact St].
    - intros G E.
      destruct (hdr57 ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666 G E) as (FP & Pd & St & _).
      split; [lia|]. split; [exact FP|]. split; [exact Pd | exact St]. }
  do 5 (split; [intros G; destruct (X4F G) as (D4 & _);
                pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D4) as BB4; pose proof (dcore_status_range _ _ _ _ _ _ _ D4) as SR4;
                lia|]).
  split; [intros E; rewrite Ai3; exact (proj2 (F666 E))|].
  split; [rewrite X3_wrap; lia|]. split; [exact (X3_wrap Y f)|].
  split.
  { (* the block function *)
    intros G BC. destruct (X4F (proj1 (proj1 G))) as (D4 & Ai4 & SB4 & Z4). pose proof (Z4 G) as ZB4.
    pose proof (bc_busy ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666 (proj1 (proj1 G)) BC) as SB.
    destruct (cfunc_inv _ _ _ _ _ _ DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL f (Hf16 ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf) _ ZB4 SB
                ltac:(lia)) as (_ & CP).
    rewrite (surjective_pairing (run_compress_func (X4g Y f) f)) in CP. cbv beta iota in CP.
    change (fst (run_compress_func (X4g Y f) f)) with (X5g Y f) in CP.
    change (snd (run_compress_func (X4g Y f) f)) with (BSg Y f) in CP.
    destruct CP as (D5 & SB5 & FL5 & R5).
    pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D5) as BB5.
    split; [exact (CS _ ZB4 SB)|].
    split; [lia|].
    intros EBD. rewrite EBD in R5. destruct R5 as (P5 & PO5 & SN5 & LK5 & MA5 & NF4 & NF0).
    assert (ZB5 : ZB ws hs PBL ILEN OCAP tot0 (X5g Y f)) by (split; [exact D5 | split; assumption]).
    destruct (bd_inv _ _ _ _ _ _ HPBL f _ ZB5 SB5 SN5 LK5 MA5) as (BOK & _).
    destruct BOK as (B1 & B2 & _ & _).
    destruct (bd_facts ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf _ ZB5 SB5 SN5 LK5 MA5) as (FP6 & AO6).
    split; [clear - NF4 NF0; unfold Z_FINISH, Z_NO_FLUSH in *; lia|].   (*           (G09 speed,     ): f <> 0 /\ f <> 4 *)
    split; [intros F1; exact (B1 F1)|].
    split; [intros F1 F5; exact (B2 F1 F5)|].
    split; [exact FP6|]. split; [exact AO6|].
    intros _. rewrite LK5. lia. }
  split.
  { (* the trailer *)
    intros (G & CASE). destruct (X4F (proj1 (proj1 G))) as (D4 & Ai4 & SB4 & Z4). pose proof (Z4 G) as ZB4.
    assert (T7 : ZB ws hs PBL ILEN OCAP tot0 (X7g Y f) /\ (f = 4 -> ds_status (X7g Y f) = FINISH_STATE)).
    { unfold X7g. destruct CASE as [[BCf F0] | [BCt EBS]].
      - rewrite BCf. cbv beta iota. split; [exact ZB4|]. intros F4.
        destruct (Z.eq_dec (ds_status (X4g Y f)) FINISH_STATE) as [EF|EF]; [exact EF|].
        exfalso. unfold blocks_cond in BCf. rewrite (proj2 (Z.eqb_neq _ _) EF) in BCf.
        replace (f =? Z_NO_FLUSH) with false in BCf by (rewrite F4; reflexivity).
        cbn [negb andb] in BCf. rewrite Bool.orb_true_r in BCf. discriminate BCf.
      - rewrite BCt. cbv beta iota. pose proof (bc_busy ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666 (proj1 (proj1 G)) BCt) as SB.
        destruct (cfunc_inv _ _ _ _ _ _ DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL f (Hf16 ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf) _ ZB4 SB
                    ltac:(lia)) as (_ & CP).
        rewrite (surjective_pairing (run_compress_func (X4g Y f) f)) in CP. cbv beta iota in CP.
        change (fst (run_compress_func (X4g Y f) f)) with (X5g Y f) in CP.
        change (snd (run_compress_func (X4g Y f) f)) with (BSg Y f) in CP.
        destruct CP as (D5 & SB5 & FL5 & R5). rewrite EBS in R5. destruct R5 as (P5 & PO5 & SN5 & LK5 & F4).
        unfold X6g. rewrite EBS. change (Defl6_5_free.bst_st (X5g Y f) finish_done) with (set_status (X5g Y f) 666).
        pose proof (sst_keeps (X5g Y f) 666) as (Qs & Qp & Qpo & _).
        split; [| intros _; exact Qs].
        split; [apply dcore_set_status; [exact D5 | right; split; [reflexivity | split; assumption]]|].
        rewrite Qp, Qpo. split; assumption. }
    destruct T7 as ((D7 & P7 & PO7) & S7).
    pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D7) as BB7.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    intros F4 W. pose proof (S7 F4) as SF.
    destruct (trl_facts ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf _ (conj D7 (conj P7 PO7)) SF W) as (FP & W8 & P8).
    split; [exact FP|]. split; [exact W8|]. split; [exact P8|]. split; [lia|].
    intros _. split; lia. }
  pose proof (dc_ilen _ _ _ _ CLY) as IL. pose proof (dc_ilen32 _ _ _ _ CLY) as IL32. lia.
Qed.

End B.

(** the hcase branch is empty at gzhead 0: no header status but GZIP, and GZIP needs a record for hcase *)
Lemma no_hcase0 : forall ws hs PBL ILEN OCAP tot0 Y, dcore ws hs PBL ILEN OCAP tot0 Y -> ~ Defl6x_T0.hcase Y.
Proof.
  intros ws hs PBL ILEN OCAP tot0 Y DY (HS & HG). pose proof DY as [CY IY _ _ _ _].
  pose proof (proj1 (deflateStateCheck_ok Y) (cf_check _ CY)) as S. unfold dstatus_ok in S.
  pose proof (di_live _ _ _ _ IY) as LV. unfold Defl6x_G.hstat in HS.
  assert (E : ds_status Y = GZIP_STATE) by (unfold GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE in *; lia).
  exact (HG E (cf_gzhead _ CY)).
Qed.

Section BU.
Variables (ws hs PBL ILEN OCAP tot0 : Z).
Hypothesis HPBL : 512 <= PBL.
Hypothesis HOCAP : OCAP < 2 ^ 31.
Variable f : Z.
Hypothesis Hf : 0 <= f <= 5.
Variable Y : deflate_state.
Hypothesis DY : dcore ws hs PBL ILEN OCAP tot0 Y.
Hypothesis AO : 0 < cs_avail_out (ds_strm Y).
Hypothesis AI : cs_avail_in (ds_strm Y) < 2 ^ 31.
Hypothesis NI : cs_next_in (ds_strm Y) = 0.
Hypothesis F666 : ds_status Y = FINISH_STATE -> f = Z_FINISH /\ cs_avail_in (ds_strm Y) = 0.
Hypothesis RK : rank_err Y f = false.

(**        's SAFEG6x at the run state *)
Theorem safeg_Y : forall gzh, DeflInst6x.SAFEG6x gzh Y f.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdSafe0bU ()) [] "#$IGp%1p%2p%3p'2g0000p,2DYg001IS10p,2wsp,2hsp,3PBLp,4ILENp,4OCAPp,4tot0p,1YO7Q!sTNg002aS11f2p,1Yp,1fO3f0g0041!ss$1g005Gg006^S12g007<S13g007aS14O1!sG$8FS15g008dS16!s]$4g009D!tr=4g00:[S17g00;5S18g00;S!t@%!u2$O3Q17Q!s>$<n!s>+h!s>/>LS19g00>i!sF%Q!tn$@IS1:Q1:Q!tl%S1;O1S1<O2!v#%O3g00@n!v>J4H!sB$5H!s<%1fp,2Hf!vH%2DYp,2AOp,2AIp,2NIp,4F666g00BAg00CMg00D[g00Eig00G7g00HEO5S1=g00IS!tR`O:OBg00JeQ1=!x$,S1>g00K!uUR!uD&O9g00MKS1?Q1?g00MfS1@Q12Q!vn&!s%2!vv$AO1S1BO1S1CO1S1DO1!w;%EO1S1F!x8%2Q1@!s0$!sr:E!s[%!sa'GO1O2O2S1HQ!tX$Q1@Q1F!x+&!sr%3PBLg00NBS1I!s{'!x\&J!s6$3Q!th%KO1S1LO2S1M!sz%N!sw$!yW&N_!yo'!y0%S1O!sE/PD!s-%QW!sM%!yY,S1P!tg'5g00S7S1Q!sJ'S1R!sB/TSS1S!sB,T!sB%g00V3S1UQ19!t~$!t{$VQ1UQ!sS'Q!sx,O2g00VPS1!tV+!s]$V!v1'O2S1X!vJ-5Q!sP/@!s4+!t8$!wr$Y!s[%Z!s[/g00WmS1[!s`'g00YHS1\Q!s9'Q1IQ1JQ1YO2S1]!sh%^!se/Ydg00[AS1!vu&O1S1`O2S1a!sL/\ZQ!sG/bO2S1c!w=+!uy$bQ1`O2!zr&O3S1d!sF$\!s8&!tW'2Q!z3%eO2S1fO2S1g!t7/^6!t70hO2S1i!t71hg00_T!xT%`g!sU-O2S1j!tQ$OCAPO3S1k!tQ+OCAPQ!t>%l!w9-jO2S1m!vp2bC!tR0nO2Q1\Q1n!u9-DO1S1oO2S1p!vr%q!sj2c`!sj0r!sj&r!tR$O2S1s!sW+g00e:S1t!{w/ug00eXS1v!y%0!s4&Q1J!sj%w!tC-ug00g1S1x!sX0x!y[-3!t//yO1S1zO2O2!u/2hPS1{!sj0{!sj-:Q!~H$1S1|!sb6imS1}!sb0!s4&Q!sU8kKS1~!sU0~!t}1;O1S20!|\%!s_/leS21!s_/!s4'Q1<O2!s$'S2!s1-3!s>,!s$;g00nBS24g00n]!sv'?g00olS25!s7-119S26Q1=f@p!#7k&4g012BS27!s:-3O2pB1000S28g013NS29Q!sp'O1S2:g013g!#8Z02;!sZ'<O2g0158p,1Yf7g016MS2=!z@$eO2S2>!yh$5!x|$S2!{9+e!z%&5!z%$!ss'@!s/'A!sN'!s\$Bg0175S2Cg017QS2D!t,%f1O3pB0000i202HapB0120S2EQ2BQ2C!si'!t-+pB1!sF$FQ!to&LO2S2GQ!td,L!td,M!td,H!s/'I!t#&!tO&L!tO,!tI'J!tI1M!tI3K!tI'YO2S2L!tI-Y!tI,]!tI,M!s/'N!tI1Y!tI5O!tI1]!tI3P!tI'oO2S2Q!tI-o!tI,p!tI,R!s/'S!tI1o!tI5T!tI1p!tI3U!tI'!|?%!s%+!~D%2VO1S2WO1S2XO1S2!v9$Z!tn,2!v9-IQ1J!s7$S2[!ty,\!s/']!ty02!vD6^!ty0!sk,!ty'_f1g0185S2`g018Og0195!zH'O2Q2?eS2aO1S2bQ2\f4Q!s3%cQ2Rf7!s3&dQ2Mf:!s3&eQ2Hf=!s3&fQ2@p-0!s%PQ18!s%%g019VS2gg01:6S2hg01:bS2ig01;NS2j!sI%<7S2k!s1&`S2lQ!s%'g01=?S2m!w:%nO1S2oO1O2Q!s`$Q!s[$Q2o!s73lQ!sY$2S2p!s9'mO2S2qO3O3O3g01=^S2r!~d$>JS2sQ2hO1!s?$>jS2t!s5$g01?JS2u!se$u!tl%?hS2vQ18O1f3!s;%Q!s62g01@FS2wQ18f3O2f3!sG'O4O4O4f1Q!sB%2O2O4g01@dS2x!sG$g01ABS2yg01AfS2z!s;'BQS2{g01C0S2|Q2|g01CPS2}g01D0S2~Q!sQ&Q2{Q!sG$Q!sB%TS30!sB7f5O6S31Q!s`9Q!s[:6O6S32!s[R7O6S33!s[R8O6S34!s[R9O6S35!s[R:O6S36!s[R;O6S37!s[R<O6S38!s[R=O6S39!s[R>O6S3:!s[R?O6S3;!s[R@O6S3<!s[RAO6S3=!s[RBO6S3>Q!{Q<E8S3?!sB;\S3@!}N%FG!s-&jS3AQ18Q14O2S3BQ!s4&:Q13Q1yO1O1S3CO2S3D!~q$GMS3E!sK'!#8P%2S3F!}v$H4S3GO!x~SCO6S3H!s[<!uC8Q!u>'HTS3I!t[$5O2S3Jg01I7S3KQ3DO4Q!t\$!tE:DO6S3LO7!s$Cg01I^S3MQ2|O1Q2y!ttTQ!td$J@S3NQ3B!td+!sw_FQ3Ng01JgS3O!s7$!uy%JO2S3Pg01KJS3QQ2XO1O3!t?4~!u8WQ3K!u3/!sS@BQ3NQ!tg&PQ3QQ1C!tW-O7O8O8O8g01Kh!sm,}O2S3Rg01LJf0f2Q2`g01M<S3SQ16O2Q17Q3Sg01M\f0f2O2Q16O3dg01NH!xm%f!t1$S3Ti214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__p!sP%7i284__p!sP%8i294__p!sP%9i2:4__p4!s4$:i2;4__p5!s4$;i2<4__p6!s4$<i2=4__p7!s4$=i2>4__p8!s4$>i2?4__p9!s4$?i2@5__p1!#A@$@i2A!s5$!t\%Ai2B!s5$!t]%Bi2C!s5$!t^%Ci2D!s5$!t_%Di2E!s5$!t`%Ei2F!s5$!ta%F!#@n[Q1?f3Q1?f4Q1?f5Q1?f6Q1?f7Q1?f!sD$9Q1?f:Q1?f;Q1?f<Q1?f=Q1?f>Q1?f?Q1?f@Q1!#T4+!xY%f1O!s}$A!#N['!s<$B!#N$B!#EL&f1!s0$f3Q2[!#OH,f3!s='!#S3$!#Dv'!s+/124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$Ff0Q23Q1lQ1iQ1gQ1dQ1cQ1aQ1^Q1ZQ1XQ1TQ1RQ1PQ1OQ1NQ1HQ1j!#Vv'hf@!#bT%!#aG$OFi2G7__arith!{T$Gi2H8__sat676!s8$Hi2I!s8'4!s8$Ii2J!s8'2!s8$Ji2K!s8'0!s8$Ki2L!s8&68!s8$Li2M!s8'7!s8$M!s>'N!s>'9!s8$N!sh'O!sz'1!s8$O!t:'P!s>'3!s8$P!td'Q!s>'5!s8$Q!u6%O3Q24Q28Q2<Q!#SF0Ngg01OnS3U!#Rj'3V!yr&!s:'g01QIO3S3WQ29!#`l&1Re!sn'5O3O1!#Kd%3XQ1?Q!#TA$A!#TA+Q27!s5-3O2f0Q3VQ3Xg01T@!sY,D!sY1D!sY/g01T_!#hF~O@g01UkS3Y!uw2!#Yf&!#ZU$yO1S3ZO!#eD$3[O3Q!sW9!sT%:Q2V!sP%\!s,%]!sWA!sM%O1S3^!#kq&!tV:3!sX'!tZ&!s$'S3_O!#YZ%Q2>Q2AQ2EQ2FQ2GQ2IQ2JQ2KQ2LQ2NQ2OQ2PQ2QQ2SQ2TQ2UQ2ZQ2]Q2^Q2_Q2bQ2\Q2cQ2RQ2dQ2MQ2eQ2HQ2fQ2@Q18Q2gQ2hQ2i!#Mb0nO2S3`g01VES3a!yB%VnQ18Q1t!#AB'bQ2pO3S3cO3Q2rO2S3d!su&!s/>!t8+3cQ2q!s`&!sB4a!s+$bQ3`O3S3e!sP,S3f!sS4e!tV$!sE&g!t?'!sN'!s8,!sA>f!s/=g!s/jd!s/I!#QL&!s$YQ!#Q}%!#P~%!wm$hQ!#Pz%!#Ba9g01WOS3i!#AdUBQ3E!#Br%3[O2!#Al'!src]!sr+S3j!sue^!ti-!s[L_!s[+!s$%!#FGC!tt:!u6e!#46+K!~{'k!w3m!#5</0!#4-+l!t1t3Q3C!t+'m!wYV!#_{/:!#6=&4!#672n!x#2!x%-3jO8O8Q3RQ3TpB212!#=#$!#>;$!#Dq$4!tD$!#8%%f0Q!#8j/f0Q!#8I/f0Q!#80+f0Q!#7[,!sI+1!sY21Q3k!s62l!s62m!sy+1Q3n!sy'!#J:$18f2!sx$!#CF4f0!#9['f@fBO!#?<$G!#>|$!#?B$!#?`$!#?~$!s+$L!s+$M!s2-N!sD-O!sV-P!sh-!#?x%Q3WeQ3Wf2f0g01X3p,1Yf>O2O2i2R1E!sK$Ri2S2S!w4%SO2i2T2HG!w0$Ti2U2HS!s2$Uf1f0O2n20010!s#$12!s/&i2V1H!sK$VQ2:Q24Q1>!#rJ,1YL!#sN,:Q2WO1S3oO1S3pO2S3qO1S3rQ!#q~-\!#q~+3qO2O2S3sQ!#N5&Yi!#@='2g01[3O3S3tO2f2Q24Q3sQ3t!#=#`=Q1JQ3pO2!#g^+!s4$!#g^$3q!#gS'3u!s/%!#gP/3p!#gP2!#gM/!se,!y%$0Q2bQ3uQ2cQ2\Q2dQ2RQ2eQ2MQ2fQ2Hf@Q2aO1!#fiU!s%2Q18!#:X&!#9x'!#9nC!#Y4Q3O!#`CR4!sX>!#Uu<!#cu<!#cZ<!#c?<!#b|<!tj=!#\F<!#b'<!#ah<!#aM<!#a2<!#`o<!#`T<!#`9:Q!#^1=L!s@<!x@9E!xrTF!sX=!so;!#:,?!#:#$uO2!#[nQK!sa'z!#:<,!u';GO6O7!s$K!#^-^g01[S!tq$!#][,3oO1O3S3v!u[TNQ3v!#^;,!#<V@!s+$!#[U$!#[M$!#[E$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$Fi2W5__p1!t1%Wi2X!s5$!t:%Xi2Y!s5$!tC%Yi2Z5__p2!#6R$Zi2[!s5$!#\b$[!#5hU!s%/!xf$?f1Q1?f2Q!#\&jfAQ1?fBQ1?fCQ1?fD!$-;-f0O2Q1@f0!z/%2fEO2!s$K!sk&3r!#\=&!#;m&!#[r3!#[f}!s+$W!s+$X!s+$Y!s+$Z!s+$[f0Q22Q1wQ1sQ1qQ1mQ1lQ1k!#\;N!#>@%fDO!#AW$Gi2\!#Ym&!#[/$\!#@s$!#A,,!#Aoki2]!t:'!#\1$]!s+$\p,2RKO4O4Q2;ei2^2_!#A0$^!s:$11f?!#YB+ei2_2BB!s_$_i2`2DS!s2$`i2a3PbY!s_$ai2b3Hs!s3%bi2c3W!s3&ci2d3CL!s3%di2e2I!s2%ei2f2C!s2%ff5f4f3f2f1f0O6i2g6co_cfgi2h6co_invi2i7co_calli2j5co_wsi2k5co_hsi2l6co_pbln7!#CT$!#Ce'6112g12h12i12j12k12l!u6$Vi2m3gzh!tO$mo").
Qed.

End BU.

(** F0b's SAFE at the call: the run state of a DI state at gzhead 0 and a covered call *)
Theorem safe0_of : forall (s0 : deflate_state) (zc : ZCall) (f : Z) (gzh : GzHeader.gz_header),
  DI s0 -> zcall_ok zc -> DeflInvCore.DADLER2 (ds_wrap s0) (zs_adler (zc_strm zc)) -> 512 <= ds_lit_bufsize s0 * 4 ->
  0 <= f <= 5 -> 0 < zc_avail_out zc < 2 ^ 31 -> zlength (zc_input zc) < 2 ^ 31 ->
  (ds_status s0 = FINISH_STATE -> f = Z_FINISH /\ zc_input zc = []) ->
  rank_err (set_strm s0 (cstrm_of_call zc)) f = false ->
  DeflInst6x.SAFEG6x gzh (set_strm s0 (cstrm_of_call zc)) f.
Proof.
  intros s0 zc f gzh DI0 ZC AD HP Hf AOc ILc F6 RK.
  pose proof (dcore_entry (ds_w_size s0) (ds_hash_size s0) (ds_lit_bufsize s0 * 4) (zlength (zc_input zc))
                (zc_avail_out zc) (zs_total_out (zc_strm zc)) s0 zc DI0 ZC AD eq_refl eq_refl eq_refl eq_refl eq_refl
                eq_refl) as D.
  apply (safeg_Y _ _ _ _ _ _ HP (proj2 AOc) f Hf _ D); unfold cstrm_of_call;
    cbn [ds_strm ds_status ds_pending set_strm cs_avail_out cs_avail_in cs_next_in].
  - lia.
  - exact ILc.
  - reflexivity.
  - intros E. destruct (F6 E) as [F4 EI]. split; [exact F4|]. rewrite EI. reflexivity.
  - exact RK.
Qed.
