(*         (Part D, unit E, E9d,           ): deflate()'s zlib header at status 42 for every window size (w_bits 9 .. 15),
   level, strategy and preset dictionary, on the set-16 UBSan image (            's                one run per level case
   with w_bits symbolic, the FCHECK as a lemma by a finite case split, the preset-dictionary header joins):
   - [mhdr] / [zhdr_mhdr0] / [zhdr_mhdrf] (the FCHECK): deflate+0x178 builds h = CMF << 8 | FLEVEL << 6 | FDICT << 5 and
     writes (h | h mod 31) ^ 31, with h mod 31 by a mulhu by 0x8421085 << 32. That word is zhdr; one finite case split
     over w_bits 9 .. 15, the four level flags and the PRESET_DICT bit (56 cases).
   - [init_blk_w]: +0x178 -> putShortMSB(s, zhdr) with w_bits and strstart symbolic, one run per level case
     (Defl6u_calls.init_blk_g is its 15-window-bit, no-dictionary instance).
   - [dict_a] / [dict_b] / [dict_c]: the preset-dictionary branch (deflate.c: if (s->strstart != 0) { putShortMSB(s,
     adler >> 16); putShortMSB(s, adler & 0xffff); }): +0x208 -> putShortMSB -> +0x224 -> putShortMSB -> +0x230 ->
     adler32(0, 0, 0). Without a dictionary +0x208 goes straight to adler32 (Defl6u_3.hdr2_blk).
   - [hdr_blk_w]: the header from +0x178 to flush_pending(strm), with Defl6g_M.hdr_stg X in DI. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefDeflateTrl1 RefDeflateHdr3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import CalleeKits6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import TreesRod6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import TreesApi6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import TrApi6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflBlkApi6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflKit6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FlushPend6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflSlow6u_8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflSlow6u_9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6uApi. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6u_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6u_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6u_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6g_M.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6w_2 () := KReplay.lz_vm "#%#HC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6U9DeflKit6u2DI!suj6uApi8DEFL_K6u!s{o9!s{$FR!s|g8!s|%_15HREGS!xA25Logic2eq!x[/!z[4Z!wI^!xW@7ds_wr!|#@Z02!u&83and00C56Stdlib6ZArith6BinInt1Z2le!u%y9ds_w_bits!u'@1!tLy;ds_strategy!t0y8ds_level!u7~trstart!x'>!sB=3powC9!tiZ2E17BitsLib2BR!|ke6Segs6u8s6u_segs!#4WoFd!u{=mu!wfz>ds_lit_bufsize!uGpRZ!}I~indow!#4T|prev!t+}head!t+}strm!#5c~!y?`!t-@<ds_hash!t1$!#:Y9x00I8!tKZ6CatSim6msteps00C!so[8PropExec4mkstK!#B9C!#CN,!uC-4True!#91]!#4F27s6u_rom!uMfgetr!#6u^:SymEx2Expr2z!}^m>Ref!yG&Hdr34zhdr!#F4;4bool00!u=_9!u=%Tac6reg_inK!t;<list!#HY-!sF81K!t{A2!#;1f6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!y+l9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#IB7notK!#PzB2!vDf5cell!xyi8p!#?Z%!u/<3na!~_?!sE$!#JEl6ZIface7arr_len!s~xge!#3Kh6p!#B-$!srjhea!{_aZ!#53&z!#53q6p!#B[$!tkg9zsl_input!#>^d<DeflBlkApi6u:zsl_outA!#WkkKit6u6RZmisc!syo3CST!usr5rod!unq3GDo!#Nw<sub!}Qs3arr!#HMx8cs!z0&!uF<ad!#Q\<6of_natC!#8$;length!u2y:cs_out_!#Nv{<cs_avai!|J$!#:u76eq_ind!yso<region_facts!#3]g6zp!#DKc!sr'5zp_in!ufo9dsh_flush!s|o8!#Ac$_iC4!zy&9micromega;ZifyClasses;rew_iff!y[$!xP2Peano2lt!siB5mkrelI!#>C?!#cL34Znat5Nat2Z6inj_lt!#P=72eq01!sb>9is_nonneg!}Y<>pow_po!sN'I!#QL<!#eA<:pow!sf9!u^,:comparison!sp>7!sL%eI!vr5:ZM!v},!s\$!xr$!#nb=!#Mw$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#S:A1!sxA=!sx0C!xo<4find!#:Z;3fs!#8C,5Lists7ListDef3nth!x;=prod!#W']3D6S@!#@P,_free3ZRFK!t@A1!uA=sndC!#]H?;bv_unsigne!#:lj6uApi5dpu_S!sxo8dpu!#cv`!s{66dpu!#:vl!sy,za!#J7ip_zalloc!tpuf!tph8zp_zfre!#mee!#zm'9frame_im!#:S82or!#~vf!#JJ/6zrh_S8!#Fn<modulo!tDr9zrh!{9$8!t#r7zrh_PB1!s}r5zrh_O!s{e4DS6u9ds6u_wrap!#[De4cell!tgj;!tg%_bits!syj=!sy$!#}tc!s{1:!s{$!#}g`!tu:!#}Z@8leb_spec!#;P;8BoolSpec!#D@=3leb!#Mr78!#Mr$_r!#3Yjw_24mhd!svo3hw!uP?tbK!#?#96Forall02I!{[_!#ni$8sidecond!#o_`!st+c_deno!#P>_!#pS+3mkE!#?~<app!t5i6NoVa!#fv`!ss,2F!#sHi3F0'K!xOo5!st_!#wG,4expr02!stp1!u`p1K!$Al?5Instr;branch_!sXZ3!#9he<cell_read_a!#V$69SatDivModCZ_mod!#SM%!s,&!#NAH1!#3i;9mod_small!#WKA9and_morph!sOB6eq_if!#q{88!#Xw$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#YuDapp!#TvE5!w3I3!#S@D7!$&Ld3rdnC!}4i2ed!#vXC1!$KJ:?!s<26BvBase=bytes_le_to_Z!v{F7!#Hq75False!#Z@A2!w7E2!tPF8!#<YB1!#;ce9scs!#;dn=!tj%_of_rev!#a973and!u2a!t=,7pins_okI!#8Fn!#_&F!|cF!sIF4!|@kvv!vni8vb_go!#?^k8f!sup7rg!su$!#E9e6!#nS$00K!srm!}Fg7flat_ok!sqf6sok!spb!x8-!wA&!x8j;symex!#dI$!#YWm4dfCu!x@f9sym!$Z#%1!#E%o8!stp7!stp<!stp4!stp3!stp9!$Wm?!t:q=!stp:!stp;!stp5!#7=fsentry00I!}{p!#VEf3run!#5Si!uZ$!ti%!$b`=N00!#oI@5bv_eq!#9kfregs!#9kj_reg!#>-jchang!$Ch`!st-sr_pi!$G<`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#J/d!vF+_log!{+A4BvWf!$+Z9x!$Uof!#q5+HREGS_via!#eu;tra!y7h6s!$Dh$!#X5:4lxor!#e>=o!$Vwj6szwrap!t9=di!#JYi:!$Us$_!$>+^!#h^4:zhdr_mhdr0!#eK<orb!uW=eq!sC=8lt!#l_$!sH=eq!#m%A7reflec!$1,B3!#`[S4!#lEpf!tOT6!x6xf!#RuD5".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

(* ===== the FCHECK ===== *)

(* zhdr's level flags (RefDeflateHdr3.zhdr0's) *)
Definition zflags (X : deflate_state) : Z :=
  if Z.leb Z_HUFFMAN_ONLY (ds_strategy X) || Z.ltb (ds_level X) 2 then 0
  else if Z.ltb (ds_level X) 6 then 1
  else if Z.eqb (ds_level X) 6 then 2
  else 3.

(* the header word as the walk computes it: h | (h - 31 (h / 31)), then ^ 31; h / 31 by the mulhu sequence *)
Definition fq0 (h : Z) : Z := (h * 2 ^ 32) mod 2 ^ 64 * 595056264183021568 / 2 ^ 96.
Definition fq (h : Z) : Z := ((h - fq0 h) mod 2 ^ 32 / 2 ^ 1 + fq0 h) / 2 ^ 4.
Definition mhdr (h : Z) : Z := Z.lxor (Z.lor (szwrap 32 (h + fq h - fq h * 2 ^ 5)) h) 31.
(* h for level flags 0, and for flags fl <> 0 (fl = FLEVEL << 6) *)
Definition hw0 (w d : Z) : Z := Z.lor (szwrap 32 (w * 2 ^ 12 + -30720)) (d * 2 ^ 5).
Definition hwf (fl w d : Z) : Z := Z.lor (Z.lor fl (szwrap 32 (w * 2 ^ 12 + -30720))) (d * 2 ^ 5).

Local Ltac fcheck_w :=
  lazymatch goal with Hw : 9 <= ds_w_bits ?X <= 15 |- _ =>
    let W := fresh "W" in
    assert (W : ds_w_bits X = 9 \/ ds_w_bits X = 10 \/ ds_w_bits X = 11 \/ ds_w_bits X = 12 \/ ds_w_bits X = 13
                \/ ds_w_bits X = 14 \/ ds_w_bits X = 15) by lia;
    destruct W as [W|[W|[W|[W|[W|[W|W]]]]]]; rewrite W; vm_compute; reflexivity end.

Local Ltac fdict X :=
  replace (negb (ds_strstart X =? 0)) with (0 <? ds_strstart X)
    by (destruct (Z.eqb_spec (ds_strstart X) 0); destruct (Z.ltb_spec 0 (ds_strstart X)); first [reflexivity | lia]).

Lemma zhdr_mhdr0 : forall X, 9 <= ds_w_bits X <= 15 -> 0 <= ds_strstart X -> zflags X = 0 ->
  zhdr X = mhdr (hw0 (ds_w_bits X) (if 0 <? ds_strstart X then 1 else 0)).
Proof.
  intros X Hw Hs H0. unfold zhdr, zhdr0. cbv zeta. fold (zflags X). rewrite H0. fdict X.
  destruct (0 <? ds_strstart X); fcheck_w.
Qed.

Lemma zhdr_mhdrf : forall X fl, 9 <= ds_w_bits X <= 15 -> 0 <= ds_strstart X -> zflags X <> 0 -> zflags X * 64 = fl ->
  zhdr X = mhdr (hwf fl (ds_w_bits X) (if 0 <? ds_strstart X then 1 else 0)).
Proof.
  intros X fl Hw Hs Hnz <-.
  assert (HL : zflags X = 1 \/ zflags X = 2 \/ zflags X = 3).
  { revert Hnz. unfold zflags. destruct (_ || _); [lia|]. destruct (_ <? 6); [lia|]. destruct (_ =? 6); lia. }
  unfold zhdr, zhdr0. cbv zeta. fold (zflags X). fdict X.
  destruct (0 <? ds_strstart X); destruct HL as [L|[L|L]]; rewrite L; fcheck_w.
Qed.

(* ===== the header's model side ===== *)

Lemma psm_st_put : forall X c1 c2, Defl6u_3.psm_st X c1 c2 = put_byte (put_byte X c1) c2.
Proof.
  intros X c1 c2. unfold Defl6u_3.psm_st, put_byte. cbv zeta. dsred.
  replace (ds_pending X + 1 + 1) with (ds_pending X + 2) by lia. destruct X. reflexivity.
Qed.

Lemma psm_keeps : forall X c1 c2,
  ds_strm (Defl6u_3.psm_st X c1 c2) = ds_strm X /\ ds_pending (Defl6u_3.psm_st X c1 c2) = ds_pending X + 2
  /\ ds_strstart (Defl6u_3.psm_st X c1 c2) = ds_strstart X.
Proof. intros X c1 c2. unfold Defl6u_3.psm_st. cbv zeta. dsred. repeat split; first [reflexivity | lia]. Qed.

(* no dictionary: putShortMSB(zhdr), adler := 1, status := BUSY *)
Lemma hdr_stg_m0 : forall X, ds_strstart X = 0 ->
  set_status (set_strm (Defl6u_3.psm_st X (zhdr X / 2 ^ 8) (zhdr X))
                       (cset_adler (ds_strm (Defl6u_3.psm_st X (zhdr X / 2 ^ 8) (zhdr X))) 1)) 113 = hdr_stg X.
Proof.
  intros X Hs. unfold hdr_stg, zl_s3, zl_s2. rewrite Hs. cbn [Z.eqb negb].
  rewrite psm_st_put. unfold zl_s1, adler32_init, BUSY_STATE. reflexivity.
Qed.

(* a dictionary: the header, then the dictionary's adler as two more putShortMSB calls *)
Lemma hdr_stg_m1 : forall X, ds_strstart X <> 0 ->
  set_status (set_strm (Defl6u_3.psm_st (Defl6u_3.psm_st (Defl6u_3.psm_st X (zhdr X / 2 ^ 8) (zhdr X))
                                           (cs_adler (ds_strm X) / 2 ^ 24) (cs_adler (ds_strm X) / 2 ^ 16))
                                        (cs_adler (ds_strm X) / 2 ^ 8) (cs_adler (ds_strm X)))
                       (cset_adler (ds_strm (Defl6u_3.psm_st (Defl6u_3.psm_st (Defl6u_3.psm_st X (zhdr X / 2 ^ 8) (zhdr X))
                                                                (cs_adler (ds_strm X) / 2 ^ 24) (cs_adler (ds_strm X) / 2 ^ 16))
                                                             (cs_adler (ds_strm X) / 2 ^ 8) (cs_adler (ds_strm X)))) 1)) 113
  = hdr_stg X.
Proof.
  intros X Hs. unfold hdr_stg, zl_s3, zl_s2. rewrite (proj2 (Z.eqb_neq _ _) Hs). cbn [negb].
  rewrite !psm_st_put. unfold ta_post. cbv zeta.
  rewrite (proj1 (proj2 (zl_s1_keeps X (zhdr X)))). unfold zl_s1, adler32_init, BUSY_STATE. reflexivity.
Qed.

Lemma hdr_stg_pending : forall X, ds_pending (hdr_stg X) = ds_pending X + (if ds_strstart X =? 0 then 2 else 6).
Proof.
  intros X. unfold hdr_stg, zl_s3, zl_s2.
  rewrite DeflateSetters.pending_set_status, DeflateSetters.pending_set_strm.
  destruct (Z.eqb_spec (ds_strstart X) 0) as [E|E]; cbn [negb].
  - rewrite (proj2 (proj2 (zl_s1_keeps X (zhdr X)))). reflexivity.
  - unfold ta_post. cbv zeta. rewrite !DeflateSetters.pending_put_byte, (proj2 (proj2 (zl_s1_keeps X (zhdr X)))). lia.
Qed.

(* tr_flush_bits only adds pending bytes (fp_pre6's pending bound covers the state before it) *)
Lemma pending_le_tfb : forall s, ds_pending s <= ds_pending (tr_flush_bits s).
Proof.
  intros s. unfold tr_flush_bits, bi_flush, put_short.
  destruct (ds_bi_valid s =? 16); [| destruct (8 <=? ds_bi_valid s)]; cbv zeta;
    rewrite ?DeflateSetters.pending_set_bi_valid, ?DeflateSetters.pending_set_bi_buf, ?DeflateSetters.pending_put_byte; lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Local Abbreviation strm := (p_strm p).
Local Abbreviation SP := (sp - 64).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Hypothesis HF : DFH ROM mem S p zp ds flush ra sp.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS6u S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Let HL : ZRH6u DEFL_K6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Hypothesis ADLN : adler32_null_run6u.

Local Abbreviation HREGS := (Defl6u_1.HREGS S p flush sp).
Local Abbreviation HREGS_via := (Defl6u_1.HREGS_via S p flush sp).
Local Abbreviation HPINS := Defl6u_1.HPINS.
Local Abbreviation dVB := Defl6u_1.dVB.
Local Abbreviation frame_img := (Defl6u_1.frame_img ROM mem S p zp ds flush ra sp HF).
Local Abbreviation psm_st := Defl6u_3.psm_st.
Local Abbreviation psm_blk := (Defl6u_3.psm_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation hdr2_blk := (Defl6u_3.hdr2_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation call_adl := (Defl6u_3.call_adl ROM mem S p zp ds flush ra sp HF ADLN).
Local Abbreviation adl_blk := (Defl6u_3.adl_blk ROM mem S p zp ds flush ra sp HF).

(* the walk kit, as in Defl6u_2 / Defl6u_4 / Defl6w_1 *)
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via _ _ _ HRG Hfr); reflexivity.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | apply even_plus_shl1; [assumption | lia | lia]
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | symex_read_auto
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia] ].

Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCu fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run fuel dirs rds vbx pvx := run_gen HPINS fuel dirs rds vbx pvx.

Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped, DEFL_K6u in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dpu_S _ _ _ HP) as PS; pose proof (dpu_strm _ _ _ HP) as Pstrm; pose proof (dpu_in _ _ _ HP) as Pin;
  pose proof (dpu_za _ _ _ HP) as Pza; pose proof (dpu_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof frame_img as FRI;
  let US8 := fresh "US8" in let UST8 := fresh "UST8" in let UPB1 := fresh "UPB1" in let UO := fresh "UO" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  unfold DEFL_FR6u in MF, Hsp.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); first [reflexivity | assumption | symmetry; assumption] end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | symmetry; assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
(* the header word: the run's x11 is mhdr (hw0 / hwf ..) up to unfolding *)
Local Ltac x11 HR :=
  let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A; cbv beta delta [mhdr fq fq0 hw0 hwf]; reflexivity.
(* the level-flags facts of one level case *)
Local Ltac flc :=
  unfold zflags, Z_HUFFMAN_ONLY;
  repeat match goal with
         | |- context [?a <=? ?b] => destruct (Z.leb_spec a b)
         | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
         | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
         end;
  cbn [orb]; first [reflexivity | lia].
Local Ltac retok := apply ret_ok_even; reflexivity.
Local Ltac frw H Hr := rewrite (H _ ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).

(* ===== status 42, zlib: +0x178 -> putShortMSB(s, zhdr) ===== *)

Lemma init_blk_w : forall regs m1 m X,
  DI m1 m X -> HREGS regs ->
  ds_wrap X = 1 -> 9 <= ds_w_bits X <= 15 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_level X <= 9 -> 0 <= ds_strstart X < 2 ^ 31 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x174)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_putShortMSB) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw S /\ getr R 11 = zw (zhdr X) /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0x204)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6w_2 ()) [] "#8@hp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Dg0088S1Ef2f1f0O<g009NS1F!s],5flush!s[$f4O5g00:_S1Gg00;9S1Hg00;WS1If2O1g00=5S1J!u\%3g00=SS1Kg00=nS1LQ1JQ11Q!ur%MO1S1Ng00>JS1Of3O1O2Q1LQ!s2%!sQ'!s%%!vR&PO1S1QO1S1RO2O2Q1KQ1Lg00?jS1Sg00@HS1Tf4!sp+!s2$!sp$!t@$U!s[,Q!sV$AjS1Vf5!sV+!s2$Q1N!sN3CIS1Wf6O1O2g00DkS1XQ!s7%g00EGS1Y!t3$!xK,Z!u5'!t{$[O1S1\O2S1]O2O2f6Q!whHQ1DQ1Ef9f8f7O<Q!ve$EdS1^g00FkS1_!tC'!s%+1!z-71!s/1!vl,`O1S1aO1!s$/S1bO1S1c!s<3d!t:71Q!sO5e!tc:1Q1b!sR1O1S1fg00H=!uv=O6S1g!vC1g00ILS1hg00IiS1i!sV$O1Q1UO2S1jf9f8O;!vK%KNS1k!w/M:f9g00L]S1lf8!xI$N=S1m!s2&O[S1n!s2&Q9S1of8O1O?!y=$GQ!{m$RWS1pf8O1Q!t1$dsO1O3!sG/T7S1q!sG%q!sG-GQ1HQ1i!s?%!uG'O3O2O2!z/$UZS1rQ1>!s%$Kg00V4S1sQ1_g00W=S1tp,2fxf=g00XDS1uQ1<!wL11!wx-!y75Q!wX/vO1S1w!wp5xg00XgS1yO3S1zf;g00YCS1{O5Q!tN'0Q!tI31!s%12!s+1[!t43!t>/|Q!t9%}f;Q1{O5!vg&!#4E90O5S1~!w1'=g00ZTS20!ta&5!ta'4O1S21O1!t&%2!v|%[[S23p,1SO1O3S24!sl+Q!sg21!sg&5O1S26!sj&7O2S28Q23g00\eS29f:!u9$3!sm<3!tN+:O2Q!wt9!s%/v!v=62;!si&<O3S2=Q16Q1!te$>Q1Gg00^BS2?g00^bS2@f0g00_oS2AQ2>Q2:Q!s/&2!s/'7!s/&!vJ0`O1S2BO1S2C!t:$!sJ4a!u>&g00`OS2DQ2>!zt$!s$&S2E!v}$`oS2FO3S2G!v,,2f1O2S2HQ20f?f1O2O3!#:i$i201rpB1120!{d%O2O2i211RpB0121O2f0Q1^Q1_Q1dQ1eQ1fQ!#3#2Q1jf;f:!~c$Q!~^O=f<Q1lf;O1Q1m!s,%n!s,%of;!~J0Q1p!s?%!~E6Q1q!sB%!~@7;!~@7!tvS>f=Q1lf<!tv%!s,$n!s,%of<!tv4<!tv><!tv;<!tv5Q!#41,Q1s!wI$!~W&AQ1zf?Q!~k3}!s:&!tC&!}U$!|m08Q23Q29f>!|@,2=!zP$!yB+!y9$C!y9/!y43!y//!vcN@f?Q1lf>!vc%!s,$n!s,%o!t^$!vc1?!vc>?!vc;?!vc7!s{-@!s{>@!s{;@!s{3!w^>EQ1zfC!w^6C!w^IB!w^BG!w^K!uh'B!uh>C!uh;C!uh5!s]-D!s];D!s]1!vE>IQ1zfG!vE6G!vEIF!vEBK!vEQqfF!uJ;G!uJ1g00aO!#5bCIfHf=!#Dn&bZS2I!sY/fI!sR'fHO8!sK%ckS2JQ1_!sB%fHO4!s>%e;S2KfHO1!s5%fXS2L!sM'p!sM,ggS2M!tY+fI!v9$g00i4S2N!sz%g00j>S2O!vT&NfIg00kLS2Pp,1pO1Q1jO3!#=_$l_S2Q!uy$A!sw&0O1g00m8S2RQ1@O1S2SO3O1S2TQ!sP'!w:$1Q!s?%!#9Q&21x!wD$!wB+O!#6}'!v22J!v2+I!v2$Q!v,%!s=$fI!u^$Q2KfI!v$$Q!u{%J!sV&!sC%!uv-J!u[+!sf$Q!ul-JQ!ug3Q!u;/L!u;4!u65!{>>NQ1zfL!{>6L!{>IK!{>BP!{>J!v{2L!v{+K!v{/M!v{$L!v{+L!v{/M!sV$L!v{5M!vj+M!v{3M!v{AO!v{H!tl'N!tl$M!tl+M!tl/N!tl$M!tl5N!t[+N!tl3N!tlAP!tlD!xg>RQ1zfP!xg6P!xgIO!xgBT!xgK!vY$P!vY$O!vY+P!vY/Q!vY$P!vY5Q!vH+Q!vY3Q!vYAS!vYF!tW$Q!tW/R!tW$Q!tW5R!tF+R!tW3R!tWAT!tWB!x0>VQ1zfT!x06T!x0IS!x0BX!x0KKfS!vD/U!vD$T!vD5U!v3+U!vD3U!vDAW!vDD!tK'V!tK$U!tK5V!t:+V!tK3V!tKAX!tK@!wg>ZQ1zfX!wg6X!wgIW!wgB\!wgK!v8$X!v8$W!v85Y!v#+Y!v83Y!v8A[!v8B!t61Z!s}+Z!t63Z!t6A\!t6>!wF>^Q1zf\!wF6\!wFI[!wFB`!wFK!u{-\!uj+]!u{3]!u{A_!u{@!sh$^!sy3^!syA`!sy<!vt>bQ1zf`!vt6`!vtI_!vtBd!vtKNf`!uf3a!ufAc!uf>!sf$b!sfAd!sf:!vL>fQ1zfd!vL6d!vLIc!vLBh!vLMd!uSAg!uS:fV!#S:OgffQ1lfeO1Q1m!s,%n!s,%ofe!#S:%g00mZS2UQ1_fgg00ncS2V!ti'!#^<$g0101S2Wg010PS2X!s8%oS2YQ1HQ1lff!#k/$12GS2Z!s:/O7!vK$!t''13_S2[!t''ZQ2W!s%$X!#^a$\Q!sw&m!sc%Q!sr&m!sr94kS2]!sr-!se+n!se1n!se-g0167S2^!sj'7HS2_!sj%!v`&1SQ1o!sX$6!sV%8TS2`!sV$!sH$!sD'4!sD%9cS2a!sA23!sA%;=S2b!wrMhfg!sg'<g01<PS2c!sK$!vk&!u~&!uF&!sQ'5!yw,!#3/?kQ1zfi!{a6i!{aIh!{aBm!{aK!x,$iQ!yy3!xv'!x2'l!t@$!x2+!s5&!xq/jQ!y`0!yS-i!yS1i!s`6!yN:!s`0n!s`0^!s`&!yD7i!yD&Q!y?%j!x|+i!y?&Q2a!s<2!vh%!y5Nkfj!sb'<Q!y0-i!y0%!s,$!u$$!sL'!y02!us'k!vU<j!vU1j!vU3k!vU<!s`0n!s`0^!s`&!vU7j!vU1k!v?+j!vU-!s<1!vUTlfk!sb'!vU0j!vU%!s,$!u$$!sL'5!|]HoQ1zfm!|]6m!|]Il!|]Bq!|]Pm!xB<l!xB1l!xB3n!xB<m!xB1m!xB3n!xB9m!xB1n!x++m!xB-!s<1!xBTofn!sb'!xB0m!xB%!s,$!u$$!sL'5!{o7o!uq<n!uq1n!uq3o!uq9n!uq1o!u[+n!uq-!s<1!uqTpfo!sb'!uq0n!uq%!s,$!u$$!sL'5!{3FsQ1zfq!{36q!{3Ip!{3Bu!{3Pq!w^<p!w^1p!w^3r!w^9q!w^1r!wH+q!w^-!s<1!w^Tsfr!sb'!w^0q!w^%!s,$n!s,%!sL%5!zO0!u5$s!u59r!u51s!tw+r!u5-!s<1!u5Ttfs!sb'!u50r!u5%!s,$n!s,%!sL%5!ykDwQ1zfu!yk6u!ykIt!ykBy!ykK!vz$u!vz9t!vz1v!vd+u!vz-!s<1!vzTwfv!sb'!vz0u!vz%!s,$n!s,%!sL%5!y/-!te$w!tO+v!te-!s<1!teT!wh$!sb%!te0v!te%!s,$n!s,%!sL%5!x_B{Q1zfy!x_6y!x_Ix!x_B}!x_K!vR$y!v<+x!vR-z!s<+y!vRW{fz!sb'!vR0y!vR%!s,$n!s,%!sL%5!x7+af{!tJ+z!tJW|f{!sb'!tJ0z!tJ%!s,$n!s,%!sL%5!wt?p+01@Q1zf}!ww6}!wwI|!wwAp+01B!wzKaf}!v=+|!v=V!uF$f~Q1of}!v@3}!v@%!s,$n!s,%!sL%5!wb&!t5QA!vZ&of~!t83~!t8%!s,$n!s,%!sL%5!wPADQ1z!vM$!wS5!s=,!wVC!tj$!wYEF!wYK!v4QC!tw&o!tU'!#z]$1=`S2d!sG$O1Q1K!sz&!s6+Q2Mg01?5S2e!t1@!t#&BO1O8!vP$!si%!u`%N!s3$g01@ES2f!s\'O2S2gQ1DO!#YS2p+01E!#d[@!xB,!ty+m!s0+n!s0+o!s0&!xNCH!xN&F!xN9F!xNLE!xNEJ!xNG!sD%f0Q!wb%E!wb2F!wb'Q!w]IE!w]'G!sd%!w]-FQ!wK=H!#i$B!t`,G!t`RF!t`'H!sd%!t`-G!t`>I!#fU>!y'1G!y'+G!y'+G!y'+G!y'EL!y'&J!y'9J!y'LI!y'EN!y'O!w<,I!w<RI!w<'K!u8$!w</J!w<>L!#jkB!tNKJ!tN'L!tS$!tN/K!tN>M!#hX<!xb1K!xb+K!xb+K!xb+K!xbEP!xb&N!xb9N!xbLM!xbER!~gQ!w&KL!w&'!vu$M!w&/N!w&>P!#l\Ap+01O!sf>Q!#l\:!wh1O!wh+O!wh+O!wh+O!whET!wh&R!wh9R!whLQ!whEV!whQ!vB$Q!vB>T!vBIR!vB+R!vB+R!vB+RO1O5f0!sZ2S!sZ+S!sZ+S!sZ+S!vv%!u}%H!#fA'!tb$O1O2Q1hQ1Z!$>G,2S2h!vc&!sX/m!sX-!sR+!sM5n!sM-q!sM2g01@bS2ig01B6S2j!tp&TO!v9$!s5$!sW&1S2k!t'-g01CUS2lg01D2S2mg01DRS2n!sA%E2S2o!sr/O2O1S2pg01FSS2q!sA/S2rO2Q2lQ2mQ!sf$Q!sa%!tF'O2S2sO1S2tQ!s_%!s?/u!ta&LQ1SQ!so$1LQ2tQ2p!y1,!#IOBY!{&&W!{&9W!{&LV!{&E[!#D}I!y05V!#Zl$!xv<W!xvIW!xv9Q2iQ!xl+W!xl%!x]/!wf6!sO'!xI%vQ!xD+!s<$S2wO2Q!wf2w!wf,v!wf1!uH7X!uHIX!uHFX!uHKX!uH,x!uH,!#vo%y!uH5y!uH,x!z-K]!z-&[!z-9[!z-LZ!z-E_!z-Wm!t''!wDF[!wDF[!wDK[!wD,z!wD,!s<$S2{!wD5{!wD,z!yd>!tw$\!twF\!twK\!tw,|!tw,!s<$S2}!tw5}!tw,|!y;Ia!y;&_!y;9_!y;L^!y;Ec!y;Wn!t''!vsC_!vsK_!vs,~!vs,!s<$S30!vs4!s9$!vs&~!xj2!tN/`!tNK`!tN+31!tN,!s<$S32!tN52!tN+31!xAGe!xA&c!xA9c!xALb!xAEg!xAM!vJ/b!vJKc!vJ,3!vJ,!s<$S34!vJ54!vJ,!$`c-!t/=d!t/,5!t/,!s<$S36!t/56!t/,5!wQEi!wQ&g!wQ9g!wQLf!wQEk!|lQ!v'7f!v''!v$,!s9&!#3o2!sE'g!sE&!|-&!sx4!sF&!s&$2!sf6h!sfBh!sf,!w0Am!w0&k!w09k!w0Lj!w0Eo!w0K!ub1j!ubBk!ub,g01H6S37!#5^,lp+01!#~v$1H!#w:$p+01n!$1%;f0!$0t'!v?$!t&$7i231z!tr$3frQ2hfEO6!st,m!$1w=h!su0!$$A&!tr0m!t7+!tr0o!$%>1!th,!sW$!#}_%!tc&o!#>J+fB!tj/n!$&+2!sN+!st0m!tg7n!t6+!tg/20!#zr1!tg,!sW$o!tg0l!#9v+f?!tg/!$$@3!sN+!st0!u]&g01HR!#fBB!$vQ'ra!#fO-,2HHO<!zv$!|X%D!sD$!yj$!sN&YQ!%%&+[O1S38O1S39O2S3:O2S3;O2S3!si/Sp,1SO2S3=!zW$l!#w&$!$~y:!s+$25!zh$!s$2S3>O2Q!t4%?O2S3@!t4'X!{m$!yo&!{g&l!z$,2h!s^&O2S3A!ti/!x`+!s[,[!s[7B!s[1]!s[3!we+!#RN$!#?,'2!sj-C!sj1P!sj3!$C],!s[,D!s[1!#zj%O2S3E!s^'_!|^-!vq/P!vV,FO1S3GO2S3H!v^&IO2S3J!t'/g01IkS3K!y<$!tf-!s8+Q2uO2S3L!tj+M!sb/K7S3N!sb+S3OQ1X!se$!s;'!|8&2k!v30PO2S3QO2S3RO2S3!y>$TO2S3UO2S3VO2S3W!#7~$3<Q3W!#7I?25!#7I$23!#7I7!s=&!#7IE22!#7IC27!#7II!u,&KQ3@Q3V!u6A9!u6&7!u697!u6L6!u6E;!u6K!u,%KQ3AQ3U!u6A=!u6&;!u69;!u6L:!u6E?!u6K!u,%KQ3BQ3T!u6AA!u6&?!u69?!u6L>!u6E!${0J!u,&KQ3CQ3S!u6AE!u6&C!u69C!u6LB!u6E!$x`J!u,&KQ3DQ3R!u6AI!u6&G!u69G!u6LF!u6E!$wQJ!u,&KQ3JQ3Q!u6AM!u6&K!u69K!u6LJ!u6EO!u6K!u,%KQ3MQ3P!u6AQ!u6&O!u69O!u6LN!u6ES!u6KMQ3Pg01LB!#@ad!#?s$!sN%O2S3XQ1L!s6'Q1J!%7[$3YO2S3ZO2p+02B!$Y+N!uM$p+02R!#FA$2Q!#j[&!s0%n!s0+o!s0&!%,R$!#D\'S!$R<D!t,$O1!$@]+!s8,!$Hm,!ss&!$IR8!si4m!si>!$B08!si4n!si3^!si,!$<-5!sT'!$<1+!sR$!sI$!sE-!yt$2a!sB8!ys%!$-&O2T!t`%!sk,<!#oT02!#p0'2!#p0'2!#p0'!sX$!$Y,Ip+02W!|\&U!|\9U!|\LT!|\EY!|\J!xI+U!z%IT!z%4T!y>6V!z%?U!z%4U!si9!z%=U!z%4U!z%6V!z%<U!z%4V!ye/U!z%1!sB4!z%WW!t`%!sk,!z%3U!z%+U!z%+U!z%+UO!$Y~:!t'$!w6?V!w64V!w66W!w6?V!w64V!w66W!w6<V!w64W!vr/V!w61!sB4!w6WX!t`%!sk,!w63V!w6+V!w6+V!w6+VO!$Z_Ip+02[!~7&Y!~79Y!~7LX!~7E]!~7SY!y2?X!y24X!y26Z!y2?Y!y24Y!y26Z!y2<Y!y24Z!xn/Y!y21!sB4!y2W[!t`%!sk,!y23Y!y2+Y!y2+Y!y2+YO!$[O8!t%$!vI?Z!vI4Z!vI6[!vI<Z!vI4[!v,/Z!vI1!sB4!vIW\!t`%!sk,!vI3Z!vI+Z!vI+Z!vI+ZO!$\#Gp+02_!|S&]!|S9]!|SL\!|SEa!|SS]!xE?\!xE4\!xE6^!xE<]!xE4^!x%/]!xE1!sB4!xEW!t`&!sk,!xE3]!xE+]!xE+]!xE+]O!$\f6!t#$!u\<^!u\4_!u@/^!u\1!sB4!u\W`!t`%!sk,!u\3^!u\+^!u\+^!u\+^O!$]5Ep+02c!zy&a!zy9a!zyL`!zyEe!zyK!wX'a!wX<`!wX4b!w</a!wX1!sB4!wXWc!sp$!sk-!wX3a!wX+a!wX+a!wX+aO!$]k4!s}%!tj-b!u-1!sB4!u-Wd!sp$!sk-!u-3b!u-+b!u-+b!u-+bO!$^4Cp+02g!y^&e!y^9e!y^Ld!y^Ei!y^K!w&'e!vf/d!w&1f!sB/e!w&Zg!sp$!sk-!w&3e!w&+e!w&+e!w&+eO!$^d/!sx%!te-f!teZh!sp$!sk-!te3f!te+f!te+f!te+!%&9%!xgAk!xg&i!xg9i!xgLh!xgE!%&>K!va$i!va/h!vaZkp+0!$&g&2i!va6i!va+i!va+i!va+!%#j%!tGVl!v{&!sm$j!tG6j!tG+j!tG+j!tG+j!$I\C2o!x$&m!x$9m!x$Ll!x$D31!x$K!vCQn!tw&o!tU'<!tS$d!sB$O!$Zn/!s6&!$OJK2m!$OJ%2!s4$n!uV&N!s3$!$KF<30!$_;M!tb%m!s0+n!s0+!tB&!x2C33!x2%31!x28!s=&!x2F30!x2E5!x2G!sD%!$_;&30!wK131!wKQ!te$8p+032!sd%!wK,31!wK>3!$_;K32!t`R1!t`'3!sd%!t`-2!t`>4!$_;K!t`%m!s0+n!s0+o!s0&!y'C7!y'&5!y'95!y'L4!y'E9!y'O!w<,4!w<R4!w<'6!u8$!w</5!w<>7!$_;i35!tN'7!tS$!tN/6!tN>8!$_;I36!xb+6!xb+6!xb+6!xbE;!xb&9!xb99!xbL8!xbE=!~gQ!w&K7!w&'!tV&!w&-9!w&>;!$_;D3:!sf><!$[wG3:!wh+:!wh+:!wh+:!whE?!wh&=!wh9=!whL<!whEA!whQ!vB$<!vB>?!vBI=!vB+=!vB+=!vB+=O1O5g01MXS3[!#=}B!#uW=!%L_&!s%%\O1S3!s'$]O1S3^O1S3_g01NmS3`g01OXS3aQ3_!sV&3_O1S3bO1S3cO2Q1XQ1J!&'|$3!&7S$8O1S3eO2S3fg01P0S3gg01PUS3hQ1HQ3aQ2mQ1Xg01Q4S3iQ3_Q3dg01QVS3j!sH$dO2Q3cQ3eQ!s7&!st$kO<g01R0S3l!$?q13!$&@$2S3mO1!$53&mQ3!$=q$3lQ2sO1S3n!sA'tO2S3og01RUS3pQ1ZQ!$9h$q!$8J%1ZO2S3r!sU&39!u]&SQ3:!xc'S3s!s/'t!sN&!s\%ug01S=S3vg01SYS3w!t,%f1O3pB0000i242Ha!yY$4S3xQ3uQ3v!t9'!t-+!y4$4S3yQ!to%1\O2S3zQ!td+1\!td+1]!td,{!s/'|!t#&!tO%1\!tO,!tI'}!tI0!sk,!tI'~f1Q3jg01T=g01Tc!uZ'O2S40Q3reS41O1S42Q3{f4Q!s3%3Q3sQ2Dg01UDS44O1g01V0S45Q!s3'PS46Q1H!s3%nS47!s3'WLS48g01X0S49!s;'X[S4:g01Y:S4;Q4;g01YZS4<g01Z:S4=!$e-$ZeS4>!yQ'S4?g01[HS4@Q!s<&eO2S4AO4g01[oS4BO7g01\OQ!t6&Q4<O2S4Cg01]1S4Df0f2Q3jQ2?g01]cS4EO2S4FQ1G!s9%^Cf0f2O2Q4EO!zy$^oQ1HQ1Sf1O3S4GO4S4Hi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q3ff0i287__arith!s<$8i296__sat5!s6$9i2:!s6%3!s6$:i2;!s6%2!s6$;!s<'<!s<%4!s6$<!sb'=5cstr0!s5$=i2>4cstr!s4$>O4O>Q2N!#3U$g01_NS4I!uK$Hg01_kS4Jg01`GS4K!s<%O2S4LQ3_g01`gQ1D!#41$2sp!#460O6S4Mg01b9S4N!s`%!y^$SO4S4OO4S4PO3g01bYS4Q!sF&4PO3!#6C$1KQ1L!#]Y'g01c6S4RQ1<f0O2S4S!{i%4SQ3H!zV%Tf4f1!&Jp%2S4UO2i2?2Hx!{Z$?!s+$2Q1=Q4!#7D0B!#7D0!sQ$1122Q!#6e`3bQ3`Q3a!s/$!#6',PO1S4V!zU&WQ3gQ!#5q0Q3iQ3bQ4V!#5V%4V!#5g+kO<Q!#5W4@!#5W%4X!#5W-4!#r@$3nQ3oQ3qQ3tQ3xQ3yQ3zQ3|Q3}Q3~Q!}v$Q!}o'!}]$Q!}e&Q!}`&Q!}[&Q48!|A,:Q!}G$Q4<Q!}=$!|z&!tz$4@Q4AO4Q4BO7Q4CQ4H!{l%!{`%!{W&4Wf!zI%8!z^%!zz%!{-/!z|/!zs%!zk6Q!zf'Q4JQ4L!vW$MQ!yr%YO3Q!ym,Y!ym1!$Ea+!y_/L!y_%Zf6f1Q4U!#>'%!yQ/Z!yQ0D!yQ:g01c`!yG3HPO4!#7[$p,1SO2g01e2!sK=!$Hp,g01fG!sP83Og01gZ!sl9!$L<%g01hmS4!#rs$!y&$1XQ!s5+!$ND,;O1S4\O2S4]O2!tD$j<!t$CkOS4^!t$1!s5'Q!sm+l]!|WSp,2HFO:g01n!$LC'!%6T&!$OU49!{g$!s$$S4_O1S4`O2S4aQ4`O2!sW4!s%5!uo$!&P73O1S4c!uL%L!skF!s%$3F!sl5!s$'Q4a!v-&n!$Rl$!v',!#683p,2HLO8!z$$Hg01obS4dp,1S!#3>%eQ1SO3g020B!sqPQ4d!$OL+!sq%f!sq'1[!sqLX!$Q,0g0232!scQ!$P',p+03J!&M{:p+03OO5!#IA,0p+03P!&J1%3e!&KY$4gO2Q!&Mg+!sU;1Z!sU&h!sU$!yj+!{\%iO1S4j!sd>N!sd&k!sd&!}W'1S4lO3!sZ9!yN%M!sL%m!sg&n!t|&!$>~%!&FkCp+03R!#Lo%P!#Lo8P!#LoK!&0wAp+03!&0zJ!uh/RQ!wKBSQ!w=$!w$7SQ!vr$!vd4SQ!vI<!sg1T!t&=T!t&:T!t&9!wKAV!wK&T!wK9T!wKLS!wKEX!wKVV!u~=W!u~:W!u~;!se1X!se:X!se7!vcAZ!vc&X!vc9X!vcLW!vcE\!vcVZ!ua:[!ua7g024G!s\$!#4n'+03Yp+03=O5g025XS4o!#vH$3Z!$c:32BO1S4pO1S4qO1S4rO2S4sQ3]Q1I!so$O1O5!$gF%!s8%ZO1Q1HQ!sz+\Q!sV$f0O5!uF$3f0!$Bf&!vB%6!sR,[!sR%!sF'!tn$6`!sl$!u4/[p+03?O5!t3/!$eC31Q21O1S4!%^c$1S4uO2S4v!t,$O!sl$!t/&83p+03]!t//\p+03@!t//]!$fL71!v>&!&aQ'S4xO2S4y!t4$T!sq$!t4&9Hp+03^!t4/]p+03A!t4/^!u=74p!t+,zO2S4{!t+$V!si$!t+&:Zp+03_!t+/^p+03B!t+/_!t+8t!t+,|O2S4}!t+$W!si$!t+&;oS4~Q1Z!uI&_!#<B%<QS5!$qO$!s@0Q1X!s5,Q1Z!sR$=5S51!sO2O3Q!s:/`!$3s$?Q!s{2a!s{1a!s{&!}zA!$$?%3!$$?83!$$?K3!$$?D3!$$?H1!uK0b!vb&=RS52Q1Hg02>0S53g02?@S54!zb&cO1Q2?!sF%@OS55Q1S!wc&!#D%%!&dj&Sn010!s#$20000O2!}=%!vC@h!vC&f!vC9f!vCEf!v;$S56!v>?j!#c5H0123g02@lS57g02AMS58g02B[S59!{$&dg02CgS5:!tm$g02E1S5;Q1HQ2AQ1H!{C$!s0$Q4i!s9'!$XB%!s=%!#E2'!s5%!wR%c!s6,O!s62!w0'Q2DQ1HO!&fH,O3O3g02ENS5<!s0$F[S5=g02GdS5>O4S5?O3S5@g02HnS5Ag02J<S5B!#ce0!s%^3cO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[Q4rQ3]g02KJS5\!#7X'1S5]O4S5^Q2AQ!x-$LXS5_Q2Fg02MfS5`Q5]Q5\Q1SO1O4S5a!sO%Q5AQ5[Q4uQ3]Q!vD5!tC%bO1S5!um$dO1S5eO1S5fO1S5gO4S5h!sp1x!sp&!sM%iO4S5j!sH'_Q4Eg02NXS5k!t^$!sE$l!sg1|!tY,!t4%mO1S5nO4S5oQ2DQ58!{b%pO3S5qO3S5rO3S5sO3S5tg02OJS5u!zw'!#:w0!s-'f8Q!~\$!s>,H!|K$!s7+f0O3!|$%S5v!#YQ5!%1I%S5wO1S5x!#YT+5w!s>%y!#YW$g02PZS5z!#Ms15{Q!$v[$!#Nw&5|!s4&4f!#eH,000S5}Q5zp!#OH'5~Q3=Q!sU,e!sU260!#Zr0pQ1Z!#L5$61!#gN+4!#gN+4!#gN+6!s/+3!#gN/4!#gN464!#gN/4!#gN265!#\=862f7!#g;$66!#\Ji!{h'2S67g02QKS68Q67!#\WB!x]0!sk+3!#\l&i2@7!#dr$!#d]$@i2A!s7&!#e+$Ai2B!s7&!sY%Bi2C!s7%1!#]-$C!s='D!sN&1!s7$D!se'E!s=&!#f4$E!t5'F!s=&!t}%Fi2G!s7&!u0%G!s+$=S6!t3%>Q4d!u<,!#ZQ$hQ3eQ2mQ3]O1S6:O2S6;O2S6<O2S6=g02R2S6>!s\+6<Q3`Q1!$~?&!vn-?!#bz&!sM%O2S6@O2S6AQ1KQ!sD1!tI/1UO2S6BO2S6CO2S6DO2S6Eg02RUS6FQ6?Q6@!s+$Dg02S>S6G!s4$?Q3jp-0Q6?O2O3Q3gQ!#g@%XQ1Hf0!#_S&X!s=%g02SdQ1X!#fT$O1i2H1y!sJ$H!sP%S6!xM4!#dh%!uX+Q6<Q6Cg02TBS6!#ag&!s%0Y!tI0!s19!$Nv$H!t'%g02ThS6J!ts+UKS6KQ1Y!tv&4O2i2I1m!sc$Ii2J1n!s1$J!v]$Z!tp'ZO2Q6;Q6BQ!tf9h!tfFh!tf/Q!ta'Q6KQ1h!t\,!tW%!tR&3e!#gu$Q6:Q1Ug02Uo!#hT%!s%%2mQ2m!t>:3h!t8&2mf0O!#?@&2Q3]Q1U!uN'UO2O<OBOBS6LO<O6S6MQ5xQ!#6,&Q5{Q5}Q5~Q!#4v7!yj%N!#4v+6B!#4v'6C!#4v+O!s/'P!#4v/6B!#4v4Q!#4v/!sk,!#4v&RQ61Q63Q64Q!#5&<Q66Q6Of:!#50%S!#50Eg02VTS6T!#558!#5LESO2S6Ug02W8S6V!#5G-!sc?67Q4@g02W_S6W!st-ZO2S6XQ10Q1:O1O3S6Y!sv&!#6A>!~c:J!sk$S6!s{$[O2O2!#lB/!#4p$@!#5]$!#5z$!s+$C!s2-D!sD-E!sV-F!sh%i2K!#5k%7!s7$Ki2L!s7&!t2%L!s+$=S6\!s/$>O4O3O6O8Q1rQ45!&q_$6]Q6]!#G~&?Q6]O1S6^g02XBS6_!#?#%eQ23Q2lg02YHS6`Q!#G%$gQ!#F|dd!#F|1d!#F|1d!#F|:Q5<O3Q5=Q5>O4S6aQ5[O2S6bQ4rO2O1Q3]O4g02ZRS6cQ6]f0O2S6d!#WZ%Hg02[4S6ef0O1Q6`Q6aQ5]O2O3O2i2M2bs!|$$MO2eQ!#Iu+Q5?Q5^O4eQ57Q58Q5@Q5aQ5s!}rH!|OJ!|BH\1S6f!|BU67Q68Q6U!{:&S6gO6S6h!#>[JSO3S6ig02\US6j!#3c&k!{<0!{6`!s+$=S6l!s/$>!#sR&HQ6`!wA$]O2S6m!s4'!#I;%2O3O1!wl4a!wl1hQ5rQ!#G5-!#Z#,cO1!s0,f7!#G9&!sB,!#G;'!z_'!#G=+!xhr1H!xk3g02]2Q1Hf1O2S6n!#D@Gg02]PS6!$&V$3O2S6p!xf$p!#D;Ai2N4__x1!uQ$NS6q!uq+f0!ui%1!s>$rf0!v&%41O1O!#CU$!xll!s+$!#CU$!wH+6<O2Q6>!s80!#C30!s?'O2S6sQ1X!sc2S6t!#f1$!sC4CO2S6uO2Q6FQ6sQ6t!s+$uQ6G!s/$s!#Bk&s!#BkA6H!yd7!#>-&!tm,!#BJ$Q!#>5$!yTINQ6PQ6QQ!#<sNQ!#<l$!yf5Q!yZ,g02^3S6v!y_8!#=%]NO2S6wQ6V!z0,S6x!#4HApQ6V!sg'RO2!s^+yO7Q2RQ4;O1!tbX6U!tW2z!tWD4@Q!#>5,S6{O8!|@;!|8'|!u-$!zL%N!#9`$}Q1Lf0!uC$S6~O!%X?+!~$$70Q1Xf1Q!#>V$S7!$@F-NS72!|p+4O1p+040O!#N,$!#>yk!s+$K!s+$!#>c%!s+$!#>`/!#>X-6^Q!#>K2Q6bQ4u!#<Z'Q!#<K+Q!#<F0g!#<F$!#<@;h!#7R0jQ5q!#7R/!#iE,!|l$!s0'f6!#7R&T!#7R4T!#7R~Q3sQ6qQ!#5`$T!#5`~!#5`$T!#5`3T!#5`:T!#5`+73!#i,+!#5`'74!zJ%!sC4CO2S75!#5`$73Q74!s+$5Q6G!s/$3!#5`%73!#5`E!wr5!#5`&T!#5`~!#5`ZQ!#5[P!#3JE!#4{+U!#4{+76!#4{-!#3]D77!#3],Sf0O2S78!#3]%UO2S79O2Q!#3A2:!zQ+!#3A$3o!#3A~!#3A^x!#3AEi!#3AAj!#3A0lQ5p!#Bq~!yOK!y5AX!#:1/!y$+!#QhD!s[,!yRC!yO$LQ1Z!yL%;!#QU,f1!#U3/N!#4q-f>!yC0!#4sl1XQ!#I/+iO2!x96l!x91!#iZ'!#8Y/!#xl,cO1!s0,f4!#8Y&!sB,!#8Y'!#PV&!#8Y~!#8Y$W!#8Y~!#8Y$Wp!#8Y2!s8-!#8Y0!#wN+S7<!xp$!sc0S7=!#8Y%!sC3CO2S7>!#8Y%<Q7=!s+$>Q6G!s/$<!#8Y&<!#8YE!wr5!#8Y&!#y=,!#8Y~!#8Y~!#8YF4@Q!#\R$!#\G%[O1O3!#8a'?!#8aQ@!#8a%78Q1Xf0Q1]O2S7A!#8W5B!zO+!#8W%m!#8W~!#8W^|!#8WEn!#8WAoO4eg02^WS7C!#3I$O2O6!s$,g02_8S7D!s[/!#vm%^Q5tO3O4S7EeQ7Eg02`ES7F!sB$!t3'eQ6a!'d]$58Q5o!s/'!#wY'!#x%'!#xT'!#yO'^!#wS+O3S7G!#]V&S7Hf0O4Q!tb+eQ6aQ7HO4S7IeQ7Ig02aYS7JQ1!$5{,hQ4gO2S7K!$>H=hQ4hO2S7LQ4jO3S7M!sG6kO2S7NQ4lO3S7O!sG6nO2S7P!$741S7QQ3vO2S7RO2S7SO2fEQ7JQ7MQ7SfA!s1$OQ7Rf=!s1$QQ3vf<Q1yO4!s$%!t6,!u7$Q!#b$'h!#b$ee!#b$1e!#b$1e!#b$H7TQ5[O2!vw17L!t}&7TQ5BQ5bO1S7U!sL4N!sL1dO1S7V!sL4P!sL1cO1S7W!sL&3!&?K'S7XeQ7Xeg02b4S7YQ7!u\$!uy$4K!#[,$cBS7ZO2S7[Q!$[H$7ZQ3eQ5[O4Q2AQ!s=/1ZQ7U!s=6NQ7V!s=54mQ7WO4Q2DQ7[!vN,S7\O3S7]eQ7]Q7JQ1KQ3=Q1X!$9Q4!s%~!s%K4!'zf1!s$3S7^!sGA!s$ES7_O1S7`O2S7aO2S7b!xU$!#<p&4iO2S7cQ1XQ4iQ!sM%dO2S7e!sM&3X!v[$!{B&3!sB$fO2S7g!sG'EQ1X!{U,!si%!~;$i!t80!{h%f!#>&$j!#O@+f!#xD$7^O1S7!~R$lO2S7m!sc1O!sc-n!#^_+fO1Q!s[%oO2S7p!s[1W!s[-q!#?#+!s[,rO2S7s!#36%tO2S7uO2S7!s5$wO2S7xO2Q7JQ3=Q7a!$,35!&35%S7yO1S7z!tF&2mQ7y!s>%{!#CGjp-0!#>Tqg02dP!sB7f3O6S7|O7S7}!#>7+zO8S7~!#>:@i2O4__p!#et$OS80!u+&1KQ78f1O2S81Q70!#>C-!s+$OS82f0Q3?p,1S!&,S$!$&I$!#Etr7zQ!wY~!wYb7|!#jQBe4S83Q!#C:%!$oA$>O2O3Q6V!#CG/3!$66$84!#aY+85!#O'IpQ!$pF'!~%$86!#D7&8!#O9C!xf'8!xf+!$Br$2lf0Q!&0>'O2S89!#b:$!t0%:!y#7;f0Q3=!y#~!#D5$Q7JQ7eQ7x!s/$cQ7d!y;~!y;f!$kIF`O2!#Tm07|!#TrKUQ6Vg02eW!y}04\O2S8<O3S8=!#U5I!xz'>!~b,1LQ4`f0O2f!$e%&SQ2ff1!t,&?!#UK0!xw'@f0Q3;!$aA&22!~y~!~y~!~y~!#`]'!~N-!x\I8=Q4@Q!~@+!xAKA!~=1f0!~5&Q1XQ8?!~3$!x77Bf0!xq%!x:$O2S8C!xD~!xD$!~>&gQ7wQ7JQ3XQ7f!xXqQ80Q!#:[$Z!$i+'+01T!zd~!zd~!zd~!zd+!#:W%Y!#hC'!#4JK!#:9$?!zlRD!zl5Y!zl&f1!#FO$8E!zn7Ff0Q3X!xD~!xD'!zd&iQ7v!zd$EQ7h!zd{I!%``++01Z!ze~!ze~!ze~1HQ!#BA2G!#BA&!#6^6!#AKLG!#AK7G!#AK'Q!#A>8Hf0Q3E!w|~!w|+!zE&mQ7u!s/$jQ7l!zEz1L!#r_+Q1UO2!#rn2!zU~!zU~!zUc!#v|/!#HuLk!#wf+8I!zMKJ!zM/79!#5f&7kO2S8K!zH7L!x#&S!ws,!x#~!x#/!zX&pQ7t!s/$nQ7o!x;~!x;f6x!#HC06z!w^KM!#GV+6}f1O2!#S79N!wT&!$0Q&Q1RO2!$0`2!|U~!|U~!|Uc!$6P/!{xMO!{x/6~O2Q!{n9P!w@&N!w4,!w@~!w@/!{n&sQ3v!s/$qQ7r!#7HzX!#qP+Q1]O2!#q_2!#7H~!#7H~!#7Ha?!yqXQ!#6k/A!yq<R!#6a+W!yq-!w@~!w@'O4!#oj,!#op,!&_:'2f:S8S!#or%i!#oref!#or1f!#or1f!#orH8TQ5ZO2S8U!#Q7%UQ7`O!%2?&!#g1&8SQ8TQ5bO2S8V!sO&V!sO>cO2S8W!sO&WQ3d!sO;dO2S8X!sO&X!sx>eO2S8Y!sO&Y!#=K$!sO8fO2S8Z!sO&Z!sO>mO2S8[!sO&[!sO'3!'1y/O2S8\eQ8\eg02gDS8]Q8T!#qU%3hQ1HO2S8^Q4N!$a3%5ZQ7`O4S8_Q2AQ!s@0b!s@&`!s@4cQ3dO4S8a!s@4d!sZ&b!s@4eQ7kO4S8c!s@4f!s@&d!s@4m!s@&eQ2DQ8^O1S8f!y11S8gO2S8heQ8hQ1yQ3veQ3veS8ig02hSS8j!{#&j!{#fg!{#2g!{#2g!{#1S8k!{&:Q8!xb$leQ8lQ7Jg02ibS8m!#|b%i!u%&k!u%fh!u%2h!u%2h!u%3n!},<oQ4Ng02k0S8pQ2?g02l<Q!$zS$1!%-{-!%1/+8qO3S8rQ2FO4S8sO4S8t!#:h%!{>%4sO2S8uQ!&qO+8qO2Q4]O2S8!$wB6!&{u%S8wO1S8!$wB,8!$wB$8y!#9A~!#9AG!#pQ,!$O'E!#Q114rO2!$0W'!#9bJz!tz&8!%Tx'lf1!sq%!#_}7{!#q0-2!#Dbz8xQ!wT~!wTK!#olJ!wN28q!#pt4<!w_T|!w_'9!{H%f1!{F,!w_7}!#oh-2!#E%|!#9N'2lQ6`Q8o!$h5$8~!yK&!t|%Q8~!t},O2eg02mHS90Q8oQ8rO2eQ2?p-0Q4QQ!~o$Q8sO3S91g02nSS92!#4|'8oQ4I!sJ03O4Q!so%93O2!%5|,101eQ8teQ1yO4g02o]S94!so/!#:g$!sr$O2S95Q8sQ2DQ95O1O3S96O4S97eQ97g030lS98p,2fxQ1_g032>S99Q!%2%I!s%>5mO1S9:O1S9;O1!s$IS9<Q2AQ2?Q2F!s/&4EQ2DQ2?!u0%=O3S9>Q2AQ1?Q7ZO1Q6cQ7Z!$gF$9?!s?6gO2S9@!s?6iO2S9A!s?6nO2S9BQ2D!s?'O1S9C!#<9'9DQ7\Q8gQ96p+03l!#9o_i!#9o1i!#9o1i!#9o19E!#9o+S9FQ5<!#9p$Q1x!%;X%jQ1{g033NS9GQ5\Q1|O1S9HQ2A!uS$B!&au%!s4%\Q2;O1S9I!s7&7U!sN,3\O1S9J!s7-]O1S9K!s7-^O1S9L!s7-_O1S9M!s7-bO1S9N!s7'[!t5'V!s82g034]S9Og035kS9Pg0379S9QQ6Zg038GS9Rg039US9SQ9PQ!s?$Q9Sg03:cS9TQ5gQ2CO2Q5\g03<!,%L4!,%7/S9UO1S9V!}z$9Tg03<OS9W!$ml&!xo$!#j&%S9Xg03=]S9YQ9SQ9Yg03>kS9Z!tN$RQ9X!s:%@9S9[Q9ZQ4\Q9TQ9XQ6Z!t,$!%9V%2!s%~1!'0g1!s;2!s5=4_O1!s$~!s$+S9!y`$]O!%ag&4qO1S9!yS$_O2S9!#J:%!%,j'9`O2!$X5$9a!wi$Q9a!wW$S9b!w{%X!vy&!t#$cO2!ye&9b!yn']!zB,5H!{V,BQ5I!s40J!s40K!s4+7W!s=-M!sK0N!s40O!s40P!s40Q!s40R!s40S!s40T!s40U!s40V!s40W!s40X!s40YO1Q2D!#4a$3!s$GS9d!sC?eQ2Dg03AGS9fO1Q9:Q!#K@$!#Ls'!#Lb'!#LQ'!#L@'!#L/'!#Kv'8eQ!#L#12!$W?$2Q7!'ML$9g!$?t$!sJ0!&oV%!sB8\!s=83!s=:]!s=9^!s=9_!s=9b!s=9c!s=85C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=%!#T72!s$US9h!s71!t9$pQ8rQ2DQ8p!#AN$iQ2D!#Cy%8pO2O1S9j!sF'Q!#D<$!s%%7Z!#X'$9kQ3hO2S9lQ7ZO2S9mQ4NQ!s4$!s/$kQ3hQ4N!sV%!%Js$O4Q3]O4S9nQ5n!ui%!s\Ex!s\&!%Ko$9o!s\Iu!t:+pQ5g!t:Kr!t:+]O4Q2DQ9m!v<%q!vZ&9S9rQ7HQ3jQ4Kg03BSS9sQ45!$TR$2S9t!t$$!s9+Q!sU$O4S9uO2Q1GQ9tg03CbS9vQ1_Q99Q9<Q4EQ9>Q9Dg03DiS9wQ1x!#DO%!#TD$9FO2Q96O5Q!$Uc&8Q9uO3dQ4Fg03F;S9xQ16f0O1Q16f!&Jg%1GQ16f2O1f1f0!$Xg'4Rf3!&/H$Rf3!%WB$S9y!#M;$!sI,!$8V$!s/$0O2!sc&6f3O1!sA$!%Wu%S9zQ9y!sB&4O1!t$$!sB&g03FY!&'v%3f0n20!#KC&12!s-%0i2P2b!$Z3$Pi2Q2b!$Et$Q!s+$JS9{Q!uM49zpB112P!s+$Q!s+$JS9|f0Q1<Q1zQ23Q1xO1S9}!$a^&x!w=%!uM$!sK%!uO$Q1<Q9}O2O3dO4i2R1!#Pr$RS9~f4f3!u/&L!%\1-g03G=S:0!#[{%m!#[{ej!s6,O!s62W!s6+!#I2,:!#=+,!#[{0:2g03HHS:3Q9rO1S:4!xb%KQ2>Q1GQ2?Q!,C=$3IRS:5g03J`Q7\g03KnO2S:6Q:4O2O2Q2FO3S:7!$Zo&!%]]&!'Vh5!v1%M7S:8!#PG%kQ:2Q9rO4!%_T4!'Xd%3!'Xd3!$Ws$!u5$NAS:9!u5&:O2O1g03OIS:;Q:2!sb$g03PVS:<!sJ&=O!'Hx&O!%_4/!%a-/!wv+n!wvfk!wv2k!wv2k!wv3>!wv<?Q!wi0!w8440!w88Q!w3+lQ:?!w3:n!w3&l!w3:?Q!v~%Q:;Q:?!ss&!vl9!%dr@!&^e%3!&^e8!s=&O3S:!'T0$!%h:953Q!%fr'lO!%fr%Q!%fm-!'\\%!%>I'!%fm4O!%hu@4!&_K7S:AO!%hx20!yN240!yNfm!yN2m!yN2m!yN3B!yN<C!yNC2!#7{%:D!yQ<nQ:C!yQ940!x@&n!x%$S:E!yT5C!yT/C!sv&!yT3!va01!vafn!va2n!va2n!va3F!va<GQ:4f1!va60!#;X$S:!vj'!s5&I!}=>oQ:G!vj:1!vj&o!vj&J!vj+1!vj'G!vj/G!sv&!vj1!}8@4!&ck%4!&ck8!s=&O3S:K!}8J40!}8740!}8d!&dQ7S:L!}83S:Mf0!yR,3!yRe!uI%!yR,!s6/!uS'!yR1N!yR:Q:4f3!yO86!y@%O!uc&!s5&P!yO=42!uW&4!uWf1!uW21!uW21!uW3Q!|'<R!{3:4!z#&2!{3&S!z&+4!{3'R!{3/R!sS%!{34!vX47!vI%T!vX&!s5&U!vX>3!vX&5!vXf2!vX22!vX22!vX3V!vX<W!vX:!'bL%4!u~%S:X!vX+5!vX'W!vX/!tF$3!vX1!~cA!&iK%4!&iK8!s=&O3S:Y!~cK4!~c84!~c@S:Z!~fG9!xO%[!~i5\!~i5]f0!yF3!sf&^Q!si3!y:06!y:&8!y:f5!y:25!y:25!y:3_!y:<`!y::8!x0&6!y:&a!x3+8!y:'`!y:/`!sS%!y:2!uv-7!uv&9!uvf6!uv26!uv26!uv3b!uv<c!uv:!'iH%4!'i1$S:d!uv+9!uv'c!uv/c!sS%!uv-!|0A!&lq%4!&lq8!s=&O3S:e!|0K8!|088!|0Bf!|0G=!{H%g!|05h!|05if0!xd,9!xd&;!xdf8!xd28!xd28!xd3j!xd:!xa:<!wY&:!xa&k!w\+<Q!%'c,4<!uBf9!uB29!uB29!uB3l!{$<m!zE/m!u7%!zE0!u^3!'oS%4!'o<$S:n!u^+=Q23!#v[$:o!sH,O3S:p!%:f+!su$!s[3!v;+=!v;f:!v;2:!v;2:!v;3q!v;<rQ9H!v;+r!uJ%2DQ9!'6c%!v@:>!v@&<!}S1>Q!v5%!s=%!{s'!%7>$:pQ9{Q!#[?'}Q:o!#[7&|!#[72}!#[7':o!#[7%!#[2%:s!}1&!,v1%|Q1yg03Q_S:t!s7%O2dO3Q:oO3S:uQ52Q1=Q:o!sY$!u<3@!u<&>!xV&v!u?+@f0!s?,O3i2S1b!xM$Sf1Q1}f0O6!su5!&ui%4!&uR$S:w!su+?!#4c%!&ul&g03RBS:x!#5U=!'t_%4!'tH$S:y!#5X3!'tbF!#5U->!#5U7>!#5UAz!#5U$S:{!#5X@C!#5X$|O!&;>?f@Q7J!|0'!w5-!uI&>!uI/!,}|9@O5S:}!u_-0f@Q22O2S:~!%;&,S;0!sJ37O2S;1!v53=!v58=!v5A;2!#8d&S;3!t63:O2S;4Q2<O3S;5!vM10fB!vG$;6!vV&!s5&7!vV1S;8O2S;9O2S;!su$;O2f0Q7JQ:}Q;;g03R\S;<p!&ZA94@f@Q2Ep+04;f8Q4FO:Q7JQ;0Q;:g03T1S;=!{~$~!#4I/@!#4Ie=!#4I1=!#4I1=!#4I1;!#_V;;?g03TOS;@Q9eQ!'4\%1!xQ+f<Q22O1S;AQ3j!vz$!xj'2S;BO6Q;0!~\&!s?'!~b$GQ1=f0!y?-!~5%Q;BQ20fA!t6$f0O6S;Ci2T1!$8E$T!v\$3Q;9Q!vW%!xW$!&\@$26Q1yQ:t!s2%!#4+$2>eS;DO2S;E!w#&;?Q!u>%;D!u>+g03UYS;Fg03V7S;Gg03VTS;HQ6ZQ2fQ2lQ;GQ!s5&lQ1h!vp-!%~p$2CO2S;IO2Q9!-:4%hQ;!&0$$Z!$%q$;JO2O2S;Kg03WbS;L!s|$LQ4dQ2fQ;KQ;LQ1hQ4d!sa$KQ6[!$:2%Q9\O!sp'9_O2S;MO2S;NO2!sJ%!&$A+!&4b$;OO2Q!sE$!s@&UO2S;PO2S;Q!tg&QQ!t\%O2Q;KO2Q1\O!x-$Rf<Q;DO1S;S!x8&;RO2O6!|A&;EQ;RO3!x:+Q;F!v6-!vE=>O1Q!v:2:z!tQ&S;TQ!v&3T!v&1T!v&3!uw%U!uw'!ug%UO2Q!u\%V!u\&V!u\-T!u\-W!z<1!#41/?!#417?!#Z^G!z}&!vW&W!#<8%=Q;WQ:{O3e!{<&7O2S;Xf0O6!{7-5Q;8!{7&;4!zg32:!zg+!$8>$;Yf<Q2:O1S;Z!t>'!yz$[!wr,4Q;YO3S;\!wu&;Y!um0<!t~+!#>I,;YQ2<!&4r&;!#>I1;Y!#>I'2<!#>I/!uO&:!}e']!uO&2>Q2Gf:f1g03X?f1Q2EQ2EQ4Ff0O5O2i2U2Hr!tT$U!s+$0S;^!$ZG-i2V3Hms!st$V!t9%i2W4__rc!s4$W!s\$Vi2X4Hinv!s4$!&;T%n211!wj$1012!ws&!sF$Ri2Y3Hf!tE%Y!sSEZ2H!-4Z$Z!sRC!#<E%!sL&0!sL-122000i2[1e!u-$[i2\4Hsok!s4$\i2]3Hfb!s3$]i2^3Hv!s3%^i2_5Hpin!uy%_i2`4Hsc!%]7$`i2a4Hsc!&'H$a!&V2%cO1g03YPS;_!s5$p+03_!%^q^f1Q40O1S;`!'-M%!s3$a!&FE%!s3$b!$L$G!%AZ%!'+s$4FQ4GO4S;!x7%!$J{<;d!$f511!$f501!$as$jO!$ODx!&\j-!%^,$!&[h1!&XY%!%qD-1ZO2!&\L/!sJ$O!&\`0d!s^$!&\`4e!sv1e!sv'!}?%!&Z-%3ZfS;ef1Q55!&_s%g!sN&S;fO2Q1S!#4r,!sF+3dO2S;g!#4u'!ss'[CS;h!sN2!#9H&!-J{';i!#5J0!s4?Q1SO3!~S$[`S;j!t%&f!tq+k!uk$X!s>4l!v$'!s>'O2S;m!u;,!sP'O3S;nQ;f!v]'!sp'h!sp+o!sp0h!sp%p!vc/Q;eQ4E!#Cw$q!vO6j!vO+r!vO1Q!vJ+j!vJ-!v=AS;s!v@8Q!v;+i!t=+t!uI0!s>,uQ1LQ3d!s>,O2S;v!u#,!sP'O3S;wQ;r!v;3k!sp+x!sp0k!sp%y!v;5Q4EO2S;z!v<+f1!v%;m!t'+{!v+G|!v+9!#Q9%SO2S;}g03\BS;~!t0&l!t0'<0g03\dS<1!u$&!sF03!tb,!sX,2O2S<3Q;{Q2?Q!s^2n!s^&S<4!ux1!um1!uJ5S<5!s736!&;m$<7f1Q;}Q;}n10212S!$1%$21012[1012JpB212S!s+$0n20!sK$!sp&!#9'$1000i2b2b!#8'$!#8\$SQ;tQ!xJ/;xQ!w~82FO2S<8Q1SQ!w1;;}Q<0Q!v3/!uv2!se%!uZ59!uZ&:!uZh!uT/!sK31!sK7Q;kQ!~Z/;oQ!~652F!~6$<;!ux$!}1;!vjF2F!{j%<<!vja<!vj9=!vj&>!vjt!uTK!y@%?!uT?!$hk4!'e'$2S<@O1S<A!$hk+<@!s>%B!$d=Y;`Q3{Q;aQ62Q;b!&AJ:3]GS<CQ1H!&GB&f1Q6nO4S<D!%}q`!&Aj$!#;8%2S<EQ4@Q6X!%3H&<F!%-s+!%~x[<E!su+G!su,gO8!$eB$!#AE<!tj$Xf0!#;#$<!%~`&!tw$IQ6i!#WX'!#W^&!%~Z+:O1fDfG!#AXy!{aB?!{a9J!{a&K!yx8o!yx'LO1S<M!yx-L!s>%N!yx~Q!y^E!xyE!xL-!y+D!&NT-<O!xyI<HQ<I!#:g&Z!vk&P!xs>=O1fGfJO3S<Q!ss$!xvtMQ!w]~!w]~!w]7!$p+$;iO2S<R!wh2S!whU;i!wh&T!wh5Q!wVy!#9A1112[11!#9AA1!#=,[!sK/1!sK;O4O6i2c2S!#hO$c!$Jx$!#LX&b!#LX&!#G:'!#Mb+!#FE,!s;+!#IW-!#NX%5!sJ2O3!s:,d!s^'!#G=1e!sv7!#NC%!$BZ>!+#C%3!+#C83!+#CK3!+#CD3!+#CH1Q;l!&5_%!$CY-g!#]g63gO!#]gBQ1!''HAl!ux&j!ux9j!ux:!''6@nf!''6K!&8~&!&'m&h!%/$xV!s6'!%-d-!#j>2<UO3S<VQ!'#b&Q!'#B8nO4S<WQ!&,N2_Q2FQ!&~L,<X!sc1z!sc$gO4S<Y!sZ/g03]eS<ZQ5gQ5\Q1ZO1S<[O4S<\Q!'#579:O1S<]O4S<!&-X,S<_O3S<`O3S<aO3S<bO3S<cO3S<dO3S<e!&<t+h!'#29<!'#21!&~o7!,+2%S<fO1S<g!#=l,!#UA$<hQ!&wx'6=Q!&wE36AQ6EQ6MQ<gQ<hQ!&iN6!&3x:iQ!&3x%`!%3:xV!s6'!%2v-!y;4i!%#f$<j!&hu-!&5M8<i!&ha'!{T$!&5M0hQ<U!&h[/<VQ5aQ<d!v9'!&ds6<U!$|S$<k!s4'!&ds9!t+%a!t+0<WQ<c!xv0!&ds,gO1!s0,f;!&ds/gO!&ds3h!&Bl/!u$%!%Htj!&Bl'Op!$8i$!&c%~!uV'!&c%0gO!&c%9g!{L%lQ!&'''!sc'S<mO2Q1KQ!sC4CO2S<n!&Bl$<lQ<m!s+$nQ6G!s/$l!&Bl%<lO!&c%I!wr0!&c%/!#8a$!&Bl/!wbH!&Bl]6|Q!&^,,8!%P1$4O!&@9~!&@9Q!#3?&<j!&^,D<i!&@9>!|d$<W!}j1jQ<b!|d0!&^,,!wp$!s0'f:!&^,/!|d1T!|d~!|d1T!|d~!|d&T!|d4T!|d;T!|d-o!#Dx+!|d,p!|d&!sC3!|d$q!|d&oQ<p!s+$q!|d$oQ<o!|d'oO!&^,I!wr0!&^,/!|d~!|d;77Q!&[P,!|d&3!|d~!|d`x!|dFi!#;PAj!#:J0XQ<a!{hr1!%B3V!%hwE!#\M'!%iTK!'-g-!&PAC<rQ!#QA$1L!#l'+!%B30S<s!~8/fBO!&[LyL!#?]&iO2Q<k!#5s5X!x51YQ<`!#5s/!'V;,!}#$!s0'f9!#5s&V!#5s4V!#5s~!#5s/V!#5s~!#5s$V!#5s3V!#5s:V!#5s,t!#RN+!#5s+u!#5s%!sC3CO2S<v!#5s%tQ<u!s+$vQ6G!s/$t!#5s&t!#5sE!wr5!#5s&V!#5s~!#5s=1!%o2n!&lzG6w!#\%'w!&[7P<x!vI$!&[7$Lf0!&|M$<y!&[74<z!z?+!#8>%2!#8>~!#8>^z!#8>Eg!#A|AY!#3/0\Q<_!$+Q$!#3h%gO2!s1&<[O2!sg6\!sg1!#Rk'!#3u/!&h>,!{%$!s0'!'RX+W!#3u4W!#3u~!#3u/W!#3u~!#3u$W!#3u3W!#3u:!#\D+S<{!~k$!sc0S<|!#3u%!sC3CO2S<}!#3u%{Q<|!s+$}Q6G!s/${!#3u&{O!&h>I!wr0!&h>/!#Bj~!#Bj:@Q!&ec,!}R&1!}R~!}R`|!}RE<!#W<A<^O4eQ!&e^$<V!&e^0O6O6!&cy+!sU$!&dV'<eO3O4S<~eQ<~Q!&eX1iQ<i!&eX'<!#_J&!#]|'!#^T'!#^w+!#_B&<WQ!&eL,=0!s,%1!&eS0iQ<iQ=1O4S=2eQ=2Q!&eN1l!&eN$=3!&eN=l!&eN$=4!&eN$=5!sG6kO2S=6!&eN$=7!sG6nO2S=8!&eN2=9!&Y>$=:O2S=;O2fIQ7JQ=5Q=;!&eY$=7Q=:!&eY$!sS$f@!&eN7!u7$!#^B+l!#^Bei!#^B1iO1Q!%WI-!#^B2=<!&e75=!$F/&=<Q!&e/4=6!sD-!&e#3=8!sD-!&dw5==eQ==eQ7YQ=<!ul%7\O3S=>eQ=>Q7JQ!&`F$!&_}$!&_b$!&_F7jO1O2S=?!#PY+j!&^+&=@O2S=!,\`0!v,%!s[&B!#BA+!s[,CO2S=!,[?0!#Z#$!s[&EQ!#[Q'!s[,FO2S=G!s[1W!s[-H!#6\+!s[,IO2S=J!y[&KO2S=LO2S=MO2S=NO2S=OO2S=P!&_x@!,hD%S=QO1S=R!#f<+=Q!s>%S!#;%k!&B2'!%kC'!&QRz=RQ!u-o8Q!&YT0!&N<~JQ7eQ=PQ!&YT'!uBr>Q!&Uw26!wK~!wKnAQ8Bf0Q!&Rb,6!wL~Q7gQ=OQ!&Rb'!uCr!&Rb7X!wO~!wOnDQ!&OP5X!wR~Q7iQ=NQ!&OP'!wRz!&OP0^!wS~!wSnGQ!&L_6^!wT~Q=AQ=M!s/$?Q=@!wTz1L!#cn+!&L_-!#c}'!wd~!wdmJQ!&I{3!%$Z%!uC~!uC'!wt&DQ=L!s/$BQ=C!wt~!#WL&Q1NO2!#W[2!wt~!wtk!&A3u!#[_/!&A3K=T!&A3-<y!&A3:=U!yq,V!yq-!w@~!w@'!yq&GQ=K!s/$EQ=F!yqsMQ!&Nq0!yq$!&Nq+!#yL'!~g~!~gmOQ!&Lt3!wt&!uC~!uC'!wt&J!&92%=HQ=I!~g{X!#Xa+!$ee-!#Xp'!wt~!wtmQQ!&Jw3!wt&!uC~!uC'!&Jw5!&Jy0Q!&Jt'!%csq!#R#'!%cW-!#U@3V!&J]$=!&Ic%=W!&I:9=V!&J]$=!&Ic%=X!sO>cO2S=!&Ic%=Y!&J]9=V!&J]$=!&Ic%=Z!sx>eO2S=!&Ic%=[!&J49=V!&J]$=!+7[%=\!sO>mO2S=]!sO&]!sO=9:O2S=^!sO&^!&K-:O2S=_eQ=_eQ8]Q=VQ!%sp$!%|rj9:!&Is$=`!%tZ5S=aO2S=beQ=bQ8iQ!&I]'!%eeqV!s6'!%eI-!yh4c!&IF$=deQ=dQ7JQ!&IA'm!te&o!tefl!te2!s6-O!s62W!s6+!%/++!u6>eQ8sO4S=f!#6_%8uQ8vQ<AQ!$^0[!#4B5zQ!&EO1!#;@z!u-r|Q!&Bv1!#;'|!}>+!$CX$=e!$B6$=gQ4rO2S=hO!&By&=g!&By/Q90Q=e!&Bt/91Q!&Ba'mQ=eQ!&BS&!s1%!&BS3=f!&BS$Q!&BN'!s\%6O4S=ieQ=iQ!&B'+!%yW%!&@_1!s/0!&@h'=j!}g%k!z[$!&?w%!&@_09B!s40!&@I/!&@p6<]O2Q!&@G+O3S=lQ7\Q=a!&@I$40!|w`m!|w2mO1Q!%jY-O3S=m!&@/5nQ1{Q9GQ!&?z9!&?r4!&?j'!&?b'!&?Z'!&?R'!&?JEQ9O!&>z,RQ!&?10Q9TQ5n!&?+$!&>Y$S=nQ9TQ!&>W,!vo$3YO2S=oO2S=pQ!&>U&Q!&>P'!s;&!&>K,=p!&>K&9!wW$_O2S=q!#9K$!$1H&Q=qO!&;9%=r!&;9$=r!t9&s!sQ$=pO2Q!&;1,=sQ!&7c?=t!%Ir&Q9;Q!#9jg=`Q!&-J2O3S=uQ9iQ!&-+0!&'q-9nQ<]!&+0Jz!&+0'!&+c+!&,J49p!&-?$!&+F'3S=vO9S=wQ=1Q3jQ!&+63!s@$O4S=!&#w%9tQ!&+11=kQ=lQ!&++'=a!#j_%=m!&++4=x!&++$Q!&$=<!%q5{V!s6'!%pq-!#:I3yQ:3Q=wO1S=z!&#q7Q:5Q:6Q=z!ys$2FO3S={!#t~&HQ!%q'A=yQ=w!%VU'!%pi,!%tU&=yQ:9!tO&!#z4$:;Q=y!sd%:<!s@&}O!&#%M42!vgfo!vg2o!#>[1o!#>[1o!#>[K~Q!w00!vk/!%J<$4f!&#8?40Q=~!vt/!%PO,2!%PO%0!$_Q2!w3&~Q!w'-~!ss&!v{9Q:Mf!%|S3!%okqV!s6'!%oO-O3S>0!vR1>1!vR=:PO3S>2!vL<2Q>1!zB0S!v54>1!v5->!#Xu$!v55!v#0!%o:qV!s6'!%nv-!yP3>3Q=z!%{W,!u|+:HQ!%q?A>3!uy0!%oA+!%{$&>3!uy/3!s\%!uy2Q:]!%x@-7!uyf4!uy24!|t1!s6/W!s6+!|tG>4Q=z!%xR,!vJ,!%xI&:f1O2S>5O!%n[~!%n[7V!s6'!%n?-O3S>6!u:27!w{0!%n&+!$%|&>7!w{/7!u%%!w{3!uv3!%wg&;!uv%8!uv>!%n[yV!s6'!%n?-!x/49!us0!%n#+!%w3&>9!us/9!t~%!us0Q:i!%tE$!us,^Q!%ku2!ug0:!%iBxV!s6'!%h~-!ug4:!ug0!%k,+!$-v&>:!ug/!tv$:!ug2!uB/;!%hIxV!s6'!%h,-!uB4;!uB0!%j4+!%s+&>;!uB/;!t~%!uB-!$sW5!%e0,0!%e01S>!-O6$!%d>E<O!%S|6<O!$u;>S>=O!%rmEA!|_%>O!%rm2>?O!$w%2!%rj,=!wn&?!wnf<!wn2<!#6M1<!#6M1<!#6MK@!x?0!%fC+!%rb0!%b&qV!s6';!#[s=>A!ya/Ap+04>!ya1!u&%!%jj+=!%no%!%jj&S>B!%q~2!sS/!uW/A!uWf>!uW2>!wk2>!wk2>!wkLC!%r5,>C!uY%!%r5DB!#Db%@!#Db0!%r5&!s=%O!%r5/>BQ:sQ!%pxB!/\|%4!/\e$S>D!t&+!%px%!/\~&!wB$!%ps>C!sp&A!sp&!&@<+!%ps&A!uU'!%pn?!-d?%4!-d$$S>F!#3Y3!-dBF!#3V-B!#3V7B!#3VAG!#3V$S>H!#3Y@!-e'E!%pk-!w$/!uF&!/a%-!%pO$!%p1-!%p#4A!uF8A!uFBI!#5v&S>J!t2$!%og0!%o^'!/aj5S>KO2S>LO2S>MO2S>N!%o[,>NQ!%oV=D!%oV'?!%oV0>MQ!%oQ7D!}tfA!}t2A!}t2A!}t2A!}tLOQ;@Q=t!%o[4Q;AQ!%oC&;!#d;$TQ7JQ>JQ>L!%fI&!%n2&!sm+!%n2,!%j\JA!%j\4>I!%j\&>P!%j\2!s8%!%j\'>P!%j\7>Q!%j\/!s5$;PO2S>R!t1&R!%j\+>PO!%j\'>SQ!%m3'>S!%m30>SO!%m3TB!uU6G!uU+!%m33>!%m30>!%m38>!%m30>!%m3'>!%m3%>!%m3,>!%m3,>!%m3>C!}=8CO!%6JBO!%m32>!%m3+>WQ>HO3eQ!%m%5>K!%m%2!zM,!%m%&;YQ;ZQ;[O6Q;\Q!%kA'!%jg0!s;$!%j`%!s+$!%jX%!s+$X!%iOGY!sLH!%jCc!tl$[!s+$!%2>$!uG%^!s+$_!s+$`!s+$!%ig&gO1Q!%ib$gp+03c!$`=_!%E_4!%hN35!$%g05!%hN$!+&vz!%hN-!$^=$!%gV1!%=_%!${e-!%hN3!sJ$O!%hN0h!s^$!%hN4i!sv1iO!%hN4Q!%hI0k!sI&S>XO!%hI6!%bW&!%ar:!%bw'>Y!%arD!%Yx9!%Da&j!tZ+Z!%Cl/!s>'!ua'!s;'!%Dd-!sJ'O3S>[Q>X!%DX2l!t&+\!sm0lO1O2S>]!vA1!%gz6n!u`+^!v';!sI'!%dtE>_!v'B!%ek'>`!u?0!s>'Q!%g,-m!v'1!sJ'O3S>aQ>^!v'3o!t&+b!sm0o!v'%c!v'1!%giE41!sx+d!usGe!us:}Q!%gY&40!sx+f!%ft1!sA'!%gT+!sS+O2S>gQ>dQ!%gQ342!s[&S>hQ!%fbi!sE$!%`B&>`Q!w2/>bQ!vf2!%ej$!uq>>fQ!u3/>hQ!%e~~!%e~?>ZQ!|T/>\Q!|02!%et$!{';!v&E<!v&U>!wz~!wz<?!tv?!$`534!-F+$2S>iO1S>j!$%_&mQ>!%rQ$>k!#:yk1!%YZ5C!u&$!s+$6nf!,,U'O4!s2/S>l!%/a`!+d3$!%eF$7O2S>m!$|Q&>n!%e;_>m!%f20>o!%e;S7;!'rN$!#89$p!%e1;!~q$>O1fA!%e1{!{%6!%d^743!yK'qO1S>r!yK-q!s>%s!yK~Q!x|E!xDE!wo-!%d1J7;Q>pQ!%c{:V!#MP%fDfJO3S>!-2+$!whtrQ!vz~!vzvS!vzP!%c56!vhy!%c5~!%c5_d2L!#Zq$df0O1Q;m!#B>+g!#A~&!#AO-g!#B;6!#Hs$;gO!%bo,h!sO'!%wH%uQ;v!$%n0!&}L?!#Lk$!-]6&!&|851!#F|0!tw%!%aT%g03^WS>uQ4\!$%n%k!#R86!&+J$!#R8<!s;$!%a\6!&zV/!%aE$n!#`P9!%aE1!&{}0O!#_<1O!%a19lQ=cO3S>v!%_g5!%_V4!%#L'!%_4-4EQ!%_/$<[O4S>wQ!%_N0_fS>x!%_N%3dO1S>yO4S>zQ<_O3S>{O3S>|O3S>}O3S>~O3S?0O3S?1O3S?2!%3]+l!%_#9@!%_#F!/`g%S?3O1S?4!#85+?!%zP$?5!%_#I?4Q?5!%_#OmQ23Q=!zr$!%,4;=e!%]J>lQ=c!%]J/>vQ5aQ?1!t\'!%]J6=c!%]J$?6!s4'!%]J9!t+%a!t+0<WQ?0!wA0!%]J,kO1!s0,f?!%]J/kO!%]J3l!%7x/!u$%!$Gaj!%]J09!%]J~!%]J$kO!%]J2kO!%]J9!&8+$?7Q!%$Z'!sc'S?8O2Q1KQ!sC4CO2S?9!%7x$?7Q?8!s+$9Q6G!s/$7!%7x%?7!%]JJ!wr0!%]J/!#4O$!%7x/!wbH!%]Jk<!$[i$8!%7x~!%7xR!}b$!$Lk$!%]JC=e!%]J>!|d$!%]J->vQ5jQ>~!|d0!%]J,!wp$!s0'f>!%]J/!|d1T!|d~!|d1T!|d~!|d&T!|d4T!|d;T!|d-:!#_N+!|d,;!|d&!sC3!|d$<!|d&:Q?;!s+$<!|d$:Q?:!|d':!%]JJ!wr0!%]J/!|d~!|d;!%]J0!|d&7!|d~!|d`x!|dFi!#;PAj!#:J0XQ>}!{hr<rQ!%Zz,9O1fFO!%Zz~=c!%Zz$?6!#3K5X!ue1YQ>|!#3K/!%Zz,!zW$!s0'f=!%Zz/!#3K0V!#3K~!#3K/V!#3K~!#3K$V!#3K3V!#3K:V!#3K,=!#I^+!#3K+>!#3K%!sC3CO2S??!#3K%=Q?>!s+$?Q6G!s/$=!#3K&=!%ZzJ!wr0!%Zz/!#3K~!#3K9<xQ!%XW,!#3K%6!#3K~!#3K^z!#3KEg!#=1AY!|d0>wQ>{f4!}E,<[!%XW$=c!'{M$?@!sj5>w!sj1z!%YC'?@!sb&>yO2!s_6z!~11!%Y;5l!%Y;/!yB$!s0'!&+a+!sB,!%Y;0!~6~!~6,W!~6~!~6&Wp!~63!s8-!%Y;5!~6&A!}+$!sc0S?B!~6&!sC3!~6$C!~6&AQ?B!s+$C!~6$AQ?A!~6'A!%Y;J!wr0!%Y;/!#>[~!#>[:!%Y;/!~6&5!~6~!~6`|!~6E<!#S,A!%Y;->v!%Y;4!%Y=-!sW$!%Y='?2O3O4S?DeQ?D!%Y=2mQ=e!%Y=4>z!s/'wQ=0O3S?EO3O3S?F!%Xt0mQ=eQ?FO4S?GeQ?GQ!%Xt040!%Xt$?H!%Xt<40!%Xt$?I!%Xt$?J!sG6kO2S?K!%Xt$?L!sG6nO2S?M!%Xt2?N!%R?$?OO2S?PO2fMQ7JQ?JQ?P!%Y#$?LQ?O!%Y#$!sS$fD!%Xt7!u7$!$9T+!'\/&=m!$8#0?Q!%Wp5?I!sb&?Q!%Wp5?K!sD-!%Wp3!uI$!sD'!%Wp5?ReQ?ReQ7YQ?Q!th%7\O3S?SeQ?SQ!%WpLn!#3g$T!#K#+n!%V%&?UO2S?V!s[1V!s[-W!#?7+!s[,XO2S?Y!s[1O!s[-ZQ!#Uw'!s[,[O2S?\!s[1W!s[-]!#59+!s[,^O2S?_!xW&`O2S?aO2S?bO2S?cO2S?dO2S?e!%Wp@n!#_,&fO1S?!&?-,?!&?-$?!%ksl!%Wp4!%SKz?gQ!u-o!%Wp3!%SJ~Q7eQ?eQ!%Wp'!uBr!%Wp4:!wK~!wKn!%Wp4:!wL~Q7gQ?dQ!%Wp'!uCr!%Wp7\!wO~!wOn!%Wp7\!wR~Q7iQ?cQ!%Wp'!wRz!%Wp0b!wS~!wSn!%Wp8b!wT~Q?VQ?b!s/$TQ?U!wTz1L!#^<+!%Wp-!#^K'!wd~!wdm!%Wp5!$e]%!uC~!uC'!wt&YQ?a!s/$WQ?X!wt~!#Ve&!%Wp-!#Vt'!wt~!wtl=TQ!%Us3!wt&!uC~!uC'!wt&\Q?`!s/$ZQ?[!wts!%Us2!wt$!%Us+!#qu'!|j~!|jm!%Us5!wt&!uC~!uC'!wt&_!%F:%?]Q?^!|j{X!#UA+!$S2-!#UP'!wt~!wtm!%Us5!wt&!uC~!uC'!%UsG=y!%TQ$?iO2Q1XQ?i!%S-:y!%TQ$?j!sO&j!sO>cO2S?k!sO&kQ!%TQ9y!%TQ$?l!sO&l!sx>eO2S?m!sO&m!%SW:y!%TQ$?n!sO&n!sO>mO2S?o!sO&o!sO=9:O2S?p!sO&p!%TQ=?qeQ?q!%TQ$yQ=aO2S?reQ?r!%S=%=~!%Qs$?seQ?sQ!%Qs,41!#Vh%!+%bqV!s6'!+%F-!$hm2?t!%QJ$?u!%QJ/>jQ!$JG[!{q6!%QJ3!#6oz!u-r!%QJ3!#6Z|!z7+!%QJ$?t!%QJ$?v!%QJ$?!12i&lQ?v!%QJ3?t!%QJ:41Q?t!%QJ'!s1%!%QJ3?u!%QJ1!s\&6O4S?xeQ?x!%QJL4EQ=jO3S?y!#a{$zQ!%PB14Q>0!%O;442!%O;~!%O;TPQ5\Q4\O1Q=nO2Q=oO2S?{!%Nm5!s;&!%Nm,?{!%Nm4?|!#3g$!%Nm'?|O!%Nm%?}!%Nm$?}!%Nm$?~!sQ$?{!%Nm0?~!%Nm@@0!%Nm-!%Mj3=vO9S@1Q?F!%LM7!s@$O4S@!tt$!%LM6!x7%!%LM4>0!%LM4@2!%LMG>3Q:3Q@1O1S@3!%K'>@!%:Q$2FO3S@4!#g5&!%@lF@1!%@l6!%Cg'3Q:9!tO&5O!%@t1:<!s@&6O!%K'N6!#7ke3!#7k13!$z'13!$z'13!$z'J@7Q!w00!vk/!#j}$8!%K'A4Q@7!vt/!%&d,6!~$&4!%,G0!w3'@7Q!w',@7!ss&!v{9!vy1!+4eB!$KN,44O1Q:ZO3!$LF&!+3[3f!%L',>!v,>!%D0A>!u|0!%Bc,!yr+!ue/!%Bc&!ue4!tW'9Q@3!%I9,!tW+:HQ!%BiA>9!tW0!%AG+!%I9'9!tW/!%AG%!tW2!w61e!w6N8O1Q:f!w6,h!w66!|&+!+-VqV!tO+j!{Y<Q@3!%Ie,!vv,!%Ie&>f1O2S@!w&?:Q>:!w&0!%Bb+!$|D':!w&/!%Bb%!w&4!tQ2!%H@&?!tQ%9!tQ>;Q>;!tQ0!%Aq+!%Fv';!tQ/!%Aq%!tQ0!xS0!%AQC!xS/<O1Q>=!xS+!%@G7!uQ0^Q!%@~2!uE0>Q>A!uE0!%>w+!%FT'A!uE/!%=U%!uE2!sx-?Q>C!sx0!%=@+!%E2'C!sx/!%;M%!sx-!$W,5>!$W,3!%9G'S@:!v_N@!%'~7@O!$Xl>S@;!w8+!%8Z=!'ay$@<O!%E52@=!}A7!vO'A!}I&C!}If@!}I2@!#:M1@!#:M1@!#:MI!x?/!%:b,!%E2&>O!x?/!t8$B!x?1!s`%!%=d+!%Ch&!%=d&S@>!%Ch1!sS0!#~D-E!vFfB!vF2B!vF2B!vF2B!#=mK?!%Ch,@?!uY%!%ChDF!#=G%D!#=G0!%Ch&!s=%O!%Ch/@>!%ChF!1t>%4!1t#$S@@!t&+!%Ch%!1t@&!wB$!%Ch>G!sp&E!sp&A!sp+!%Ch&E!uU'!%Ch?!0~q%4!0~Z$S@B!~74!0~tF!~42F!~48F!~4BC!~4%S@D!~7AK!%CkP!w'/!uI&!1xF-!%Ck=!uI/E!uI8E!uIBE!#4W&S@FQ!%Cn=!1y25S@GO2S@HO2S@IO2S@J!%Cn,@J!%Cn>H!%Cn'C!%Cn0@I!%Cn8H!}zfE!}z2E!}z2E!}z2E!}zLKQ;@Q@0!%CnL@FQ@H!%Cn2!sm+!%CnDGQ4\!%AE5E!%AE0O2Q1hQ@E!%AG&@L!%AG2!s8%!%AG'@L!%AG7@M!%AG/!s5$;PO2S@N!t1&N!%AG+@LO!%AG'@O!%Cv+@O!%Cv0@O!%CvD!u]:F!u]8C!u]+!%FU3@!%FU0@!%FU8@!%FU0@!%FU'@!%FU%@!%FU,@!%FU,@SQ!%C~3!}P/G!}P8GO!$poBO!%D%2@SO!%D%&@SQ@D!%D%9@G!%D%2!z`,!%D%~!%D%~!%D%rkO1g03`XS@!$^5$Q4\p+03g!$K3_!%D1E9!#o}09!#m`$!&R[z!%D1-!$Jz$@U!%C<2!$x7%!$bO-!%D43!sJ$O3S@V!s=0!%@M$@WQ!%D:4m!sA%X!t#,m!t#&S@Y!$rF+!%=_%!%DC/o!sO+ZO!%DC6!%>~&!%A>:!sF,!%D@PS@[Q1SO3O1!%A@-n!t\+\!$~'/!s>'!ul'!s;'!%A@-!sJ'O3S@]Q@ZQ!%A@040!t&+^!sm/!+qi$S@_!vF4!%DH5!%?A&2S@`!%AV:2!v0LS@a!s73b!v35!%BO+@c!uG0!s>'Q!%%8,41!v30!sJ+O3S@dQ@`!v333!t&+e!sm0!${-$@f!v34!%DPF5!s{+g!u{Gh!s73i!u{,!%6A4!0Ug$2S@jO1S@k!#l{&mQ@!&w@$@l!#3Vj!&\n9!'oEEG!'oEC!'og+7|!%2HD!s+$OS@m!ta&7;Q>pf3!%2S4!s+$OS@nf0!x$,1S!vn&S@o!#Mx+fDfO!#9k%!#5_qS@p!%IR+4!xz+q!%Hu2!sA&!%IR,!sS'O2S@rQ@gQ!%IR46!s[&S@sQ2QQ<7O1S@t!y@87!y@'uO1S@v!y@-u!s>%w!#9pk@mQ!w:$!w#+EO1fGfR!w#{xQ@x!%70kQ@cQ!~{/@eQ!~W5!%LA$!}b5y!}b,@pQ@qQ!x#/!wj&:O1S@zf1Q!u-q!uSJ\Q!#8]-@^Q!#894!%LQ$!#744{!uS-!vBG<!vB9|!sm-kQ!#4O~!%?qJo!%?qCn!#4OW}!ta&<HQ<I!#4O>~!|;&V!#4<&AfK!|;y!zR:>O1SA0f1Q@vQ!~go}Q!uR1EO1fDfN!~gzA1QA1!~g~!~g7?!{K8A2!{Kz!{E4!/pE2!/X%$!zZ7Q!/W]uA!#JZ$!ym;KO1SA4!ymt!uzD!/[n8<OO6!v;<<PQ!/Z~&!vDu!t9%>!u}~!u}OS!u}?T!u}~!t3%!%MK~!%MKZQ@UQ@VQ!#P]'@XQ@Y!#BH&hQ@[!/{~$4\O3f1!#<38!sS,b!sS1!#3L6!sS,i!sS1!#32o!#H}~!#H}$!%]l>g03anSA7Q1HQ6UQ8<O3SA8Q68Q8<!%^#&A9!#<<DSA:Q!%U2'!vW+!0$Y%SA;!vZ$SA<!#<M4SA=f0!#IZ1!#X;wSA!#5X6!tz+<6!tz&?!xV+!~gpA:Q!u`-!#H;&!u`z@QA@!}xS1!#<RP!|+,y!|+0!w+B9!w+&A!sV+!tzp!uGJ!~zA{!~zO|!~z~!~z6!#GPq!~:IB!#GG'Q!}y9Cf0!#G?1!#c6x!yp?=!yp&D!}vzBQ!u]-!#GJ&!}vzEQAE!}v~!}v0A2!{$0!%1F$!s8$!w4?J!w4&F!w4y!{`X!+MM@?Q6VQ!%rl+AG!%rle!-u-'SAH!#<^GQ!#<Y%X!#<Y%I!#<Y/!+YaILQ3df0O2SAJQ8E!#<],!0>I%AK!w[$!}_5!z}0AfJO3SA!%4>$!}_t!x|~!x|J!xOE!wzQ<R!wz&M!wzV!wp2;!#E$$SAN!wp:Q!w^y!#3ZV0!#<V[!%oqH6O6i2e2L6!vL$!$3R$!%oG-!&5a$!+p{'k!#mY&!+p;1!s>&3Q>YO2Q<2Q!+p^4!&3?%!$=e0!,d,@29p!&%o'3Q!,bq4f1Q<4!+R8+>uQ1JQ4bO1SAO!#}t$!&rE$!#}t2!&4;$!$0F<APO!s>$!%oh7S!$4P32!$4P9!%oh1!&oZ0O!$391!s-&3SAQ!%ok140Q=~O3SAR!%okY!%oZ-4EQ!%oU$>yO4SAS!s@05`!s@,T!%og$AUO3SAVO3SAWO3SAXO3SAYO3SAZO3SA[O3SA\!%J6'40!%ol9D!%ol4!+aM$!+O>I!sR%!%o=L41Q23Q?wO!%C6>?t!%o==!&w\$5^O4eSA]!wY&ARQ5aQA[!t_'!%o@7~!%o@$A^!s4'!%o@8!t/&a!t/$_!t/,<WQAZ!vp0!%oC,oO1!s0,fC!%oC/oO!%oC240!+$=0!+e_]!$eZ4!%oC0=!%oC~!%oC$oO!%oC2oO!%oC9!&?S$A`Q!%@,'!sc'SAaO2Q1KQ!sC4CO2SAb!%N$$A`QAa!s+$bQ6G!s/$`!%N$%A`!%oCJ!wr0!%oC/!#4,$!+$=0!wbG!%oCk@!$-W$<!%N$~!%N$Q!}h%!$jd$!%oCC?t!%oC=!|g%<W!|g$c!}p-jQAY!|g0!%oF,!ws$!s0'fB!%oF/!|g1T!|g~!|g1T!|g~!|g&T!|g4T!|g;T!|g-d!$2W+!|g,e!|g&!sC3!|g$f!|g&dQAe!s+$f!|g$dQAd!|g'd!%oFJ!wr0!%oF/!|g~!|g;!%oF0!|g&;!|g~!|g`x!|gFi!#;YAj!|g$g!#:P,XQAX!{kr!%oI0=O1fJO!%oI~=~!%oI$A^!#3Q5X!uh$h!uh-YQAW!#3Q/!%oL,!z]$!s0'fA!%oL/!#3Q0V!#3Q~!#3Q/V!#3Q~!#3Q$V!#3Q3V!#3Q:V!#3Q,i!$<c+!#3Q+j!#3Q%!sC3CO2SAk!#3Q%iQAj!s+$kQ6G!s/$i!#3Q&i!%oLJ!wr0!%oL/!#3Q~!#3Q9!%oL0!#3Q%:!#3Q~!#3Q^z!#3QEg!#=:AY!|g$l!|g,>wQAVf8!}K,!%oO'~!%oO$Am!sm5>w!sm$n!sm,ASQAU!%p>+~Q>yO2SAoQ!se7AS!se$p!se-T!%p9%!uI$AmQAoO3SAq!s`4T!%p7+AR!%p7640!%p7/!z,$!s0'!&=q+W!~y5W!~y~!~y1W!~y~!~y&W!~y4W!~y;!#TM+SArQ!$Mo&!~y-s!~y&!sC3!~y$t!~y&rQAs!s+$t!~y$rQAr!~y'r!%p7J!wr0!%p7/!#?L~!#?L:!%p7/!~y&9!~y~!~y`|!~yE<!#T#A!%p7-ARO2O6SAu!%p<=!s\%!%p<'A\O3O4SAveQAv!%p<141Q?tO3SA!#Xe&!%p?'AT!s/'SQ?EO3SAxO3O3SAy!%p?/!%6C$AyO4SAzeQAzQ!%p?14!%p?$A{!%p?=4!%p?$A|!%p?$A}!sG6kO2SA~!%p?$B0!sG6nO2SB1!%p?2B!%@V$SB3O2SB4O2fQQ7JQA}QB4!%pJ$B0QB3!%pJ$!sS$fH!%p?7!u7$Q!'MG$!%oy4A|!sD,!%oy4A~!sD-!%oy3B1!sD-!%oy5B5eQB5eQ7Y!'N^%4!%oy$B6eSB7QB6Q!%o|K42O1O2SB8!#K]'42!%n5&B9O2SB:!s[1V!s[-;!#?g'!s[-<O2SB=!s[1O!s[->Q!#VX&!s[-?O2SB@!s[1W!s[-!%~7+!s[-BO2SBC!x<&DO2SBEO2SBFO2SBGO2SBHO2SBI!%o|?!t/$!t1$JO1SB!%?t'mQBJ!s>%L!#9Kk!%o|4!%kWzBKQ!u-o!%o|3!%kV~Q7eQB!}3$!%o|$!uBr!%o|4>!wK~!wKn!%o|4>!wL~Q7gQBHQ!%o|'!uCr!%o|7`!wO~!wOn!%o|7`!wR~Q7iQBGQ!%o|'!wRz!%o|0f!wS~!wSn!%o|8f!wT~QB:QBF!s/$8QB9!wTz1L!#^r+!%o|-!#_%'!wd~!wdm!%o|5!%8L%!uC~!uC'!wt&=QBE!s/$;QB<!wt~!#W=&!%o|-!#WL'!wt~!wtl!%o|6!wt&!uC~!uC'!wt&@QBD!s/$>QB?!wts!%o|2!wt$!%o|+!#rV'!|j~!|jm!%o|5!wt&!uC~!uC'!wt&C!%dl%BAQBB!|j{X!#U-+!$~}-!#U='!wt~!wtm!%o|5!wt&!uC~!uC'!%o|G>3!%o|$BMO2Q1XQBM!%nY9>3!%o|$BN!sO&N!sO>cO2SBO!sO&OQ!%o|8>3!%o|$BP!sO&P!sx>eO2SBQ!sO&Q!%o&9>3!%o|$BR!sO&R!sO>mO2SB!2/Y%BS!sO=9:O2SBT!sO&T!%o|=BUeQBUeQ8]Q>3!%o|$BVeSBWQBV!%p#%@7!%p#$BXeSBYQBXQ!%p&-5Q>4!%n`$BZ!%n`/!$NC^!zU6!%n`3!#5Sz!u-r!%n`3!#5>|!xs+!%n`$>4!%n`$B[!/\|0B[!%n]3>4!%n];!xN$!%n]&!s1%!%n]3BZ!%n]2!s\%6O4SB\eSB]QB\!%n`O!s/+9=!%Bl&SB^!%nh28Q>6!%nh56!%nh~!%nhYAO!%nh/B_!%nh5!s;&!%nh,B_!%nh4B!/Rj2B!/Rj'B!/Rj%B!/Rj%B!/Rj$B_!%nh0Bb!%nh@BcQ!%nhCBdQAy!%nh7!s@$O4SBeO!%nh9!x7%!%nh56!%nh%SBfQ!%nk+Be!%nkH9Q:3QBdO1SBg!%nk>Bg!v4$2FO3SBh!#ea&!%fF$SBi!$B{-Q!%fI3Bd!%fI6!%gz'9Q:9!tR&j!%XH'!%fQ%:<!s@&kO!%nnN:!%M'e7!%M'17!%M'17!%M'17!%M'JBlQ!w30!vn/!#iT$<!%Pa$SBm!vw<8QBl!vw/!%Um,:!~1&8!%Um$Bn!w94BlQ!w1,Bl!sv&!w%9!%jdS!$J]&!%jdG!zH,:!v3=@!y{$o!v&<:!sd$d!%iB6!y{+:!uh-!%iB&!uh4!tZ';QBg!%nw,!tZ+:HQ@9O3SBp!tZ<;!sd$d!%iK6!#le';!tZ/!%iK%!tZ2!%iMS!w<+!%iMF:0Q>@QBg!%m[,!uZ,OQ;7O3SBq!uZ<>Q>A!uZ0!%i`+!%mR'A!uZ/!%i`%!uZ4!tH2TQ:|O3SBr!tH<?Q>C!tH0!%j0+!%mI'C!tH/!%j0%!tH0!vz0!%ihF!vz+@O1Q!%i7,!%h[7!uH0^Q@<O3SBs!uH<BQ>O!uH/!%g9,!%mL'O!uH/!tW$B!uH3!sx-CQ@?!sx0!%f|+!%mL&@?!sx-!%e1&!sx-!$Ti5!%c',0!%c'1SBt!vbND!%UI7DO!$VS?BuO!%mLEI!%b;6SBv!{h7!vL'E!#9$%G!#9$eD!#9$1D!#9$1D!#9$1D!#9$Kw!x?/!%dC,!%mL&@K!x?/Kp+04F!x?1!s`%!%gH+!%mL&!%gH&SBx!%mL1!sS0!%bP-I!vIfF!vI2F!vI2F!vI2F!vILy!%mL,By!uY%!%mLDJ!#;z%H!sH$!uo+!%mL&!s=%O!%mL-SBzQBx!%mOF!4\b%4!4\K$SB{!t,+!%mO%!4\d&!wE$!%mO+SB|!ss5K!ss&I!tw1!%mO&I!x=+}!%mR@!3k5%4!3k58!s=&O3SB~!~:NJ!~:8J!~:AC!%``%SC!~=B!3k|7SC2!~=1!%mU-!w1/!uO&!w2'SC!%mXE!uO+I!uO8I!uOB4!#4c&SC5Q!%mX=!4a_5SC6O2SC7O2SC8O2SC9!%mX,C9!%mX>L!%mX'G!%mX%SC!%m[&C8!%m[8L!~1fI!~12I!~12I!~12I!~1KC;Q;@QBc!%m[LC5QC7!%m[2!sm+!%m[FAO!%j|5I!%j|0SC<O2Q1hQC4Q;JO2SC=O2SC>!%k&2!s8%!%k&'C>!%k&7C?!%k&/!s5$;PO2SC@!t4&@!%k&+C>O!%k&'CA!%ma+CA!%ma0CA!%maF!uc8J!uc3B!tU&0!uc&CO2SCD!uc4D!uc1D!uc9E!uc1E!uc+F!t4&F!uc-D!uc-!uP$!uV$!%mg-!}_+K!}_8K!}_BHO!%mj6CGO!%mj&CGQC1!%mj9C6!%mj2!zo,!%mj~!%mj~!%mjroO1Q!%me$oQAOp+03k!-QQq!%me3=!#mf0=!#kI$!&f3ySCI!%mh/!$HS$CJ!%lj2!$v:%!$`q-!%mh3!4?~$3SCK!s=/!%ip%CLQ!%mh3!%gm$SCM!$=;+1!t#&SCN!%mh?43!sO+OO!%mh5!%hA'!%gd:!sF,!%mhQCP!%j[52!t\+Q!%io/!s>'!ul'!$?L+!%l[0!%mh%CRQCOQ!%j[14!t&+S!sm04!v[%T!%mhG!%cW%2SCU!v0;6!v0LSCV!s73W!v36!%kg'CX!uG0!s>'Q!%ly-5!v31!sJ'O3SCYQCU!v337!t&+Z!sm07!v3%[!%mhW9!s{+\!u{G]!s73^!%mh>!3>m$2SC_O1SC`!#l'&mQC_!s>%a!#3Yk!%gN3FO1fDfS!%[eyCb!%kO+8!va+c!%jr2!sA&!%kO,!sS'O2SCdQC\Q!%kO4:!s[&SCeQ!%kG9;!vw'fO1SC!'7f,C!'7f$Ch!vw}IO1fGfV!vw{iQCi!%_^lCXQ!|Z/CZQ!|65!%kG$!{A5j!{A,CbQCcQ!ww/CeQ@zf1Q!t~q!uKJQQ!#64-CSQ!#5h4!%k?$!#4c4k!uK-!v:G<!v:9l!sm-`Q!}~o!%fe2FO1fA!%vOz!xD6A0f1QCgQ!|Qo!uJ3IO1fD!%tr{CmQCm!|Q~!|Q7?!y=9n!y=3!%fc'!w?64!w?+!%ck'!s5&!%`{~!%`{`SCoQCJQCKQ!#Cs'CMQCN!#7w&hQCP!%Az$CpQAOO3f1!}u9!sV,W!sV&q!sV+!wG7!sV,^!sV&r!sV+!}Gp1!%a/~!%a/CQ!%`t$!-sS$AOO2SCs!%L:&Ct!%UkECuQ!%a#1A;!vG$SCv!%FN4SCwf0!#?#13SCx!sy$!}^ty!{l6!tr&?!x;+!#48oCuQ!uX-!#=`&3SCz!uXy{QC{!%Uwl!{oBj!{o&|!vZ+!w#>A!sK+!trp!u?J!~`Ak!u?&}!~`Jl!sV&~!~`~!~`1!%`mq!~$HD!&%6+Q!}r8D1f0!#>s13SD!%/rx!yn<D!}oyD0Q!uU-!#>~&3SD!#XpxD4QD4!}o~!}o1n!z~%D5!z~~!z~S!%Yk,!%ZWD!%_1F7!%Z5$D6Q68Q!#:c'!/9lM3dO2SD7!#UQ$f1O2SD8!vc,!#U5&!vh%9!vh$!|25!|/0>fKO3SD!3QA$!|/~!|/1F!xS'!%#O$AOO2!|:`!xLX!2`LV>mQ68!%dy,D;O6SD<!y=CD;!y_lM!yQ4!ySHGQ1H!yV%3SD=!&&r'!s?&!#Vj%D>!yo&2O2SD?!wt'N!y_7!ye9;fGfKO4SD!y'%8i2f8!2z8%!%0?$fi2g!s8'!#7<$gi2h!s8'!#4w$hi2i!s8'!#M4$ii2j!s8'!uX%ji2k!s8'!ud%ki2l!s8'!2kQ$li2m!s8'!{A%m!z]/!#5110!#>-~!%b?On2E!%b?$nf0O1Q2QQ<4O1!%`H212Q9^O1O1SDA!#pZ$3oO1Q!%_t%!%^V'!%^Fd!%^5-2F!%^5-DB!%^5$DCO3SDDO3SDEO3SDFO3SDGO3SDHO3SDIO3SDJQ!%[^1DIQ!%Zg1DHQ!%Q81DGQ!%Ga1DFQ!%E11DEQ!%;Z1DDQ!%:}1DCQ!%:P-!u-$!&NB$Aq!%\T4DBO4eQ!%0ONDJO3O4SDKeQDK!%0O%!%0?4DBQ!%01%DL!%015DLO4SDMeQDMQ!%'|$!$V^$!$VL$!$P+T!'?a$O3SDN!$Oy~!$Oy~5\QDA!$Oy/DO!$Oy5!s;&!$Oy,DO!$Oy4DPO!$Oy0DPO!$Oy%DQ!$Oy$DQ!$Oy$D!74u$DO!$Oy0DR!$Oy@DS!$OyDDTQDL!$Oy7!s@$O4SDUO!$Oy9!x7%!$O]/DU!$O]MDTO1SDV!$O]>D!1'T$2!}y$WQ!$OOBDT!$OOD!tD%X!$OO5!s@%YO!$OOHBlQ!u20DWQ!$MEB!tm-!$M'8!te,!$M'&!t]:!$M'S!#7;&!$M'S!uZ4!$LuA!wI/!$Lu7!wA-!$Lu%!uZ4!tL';QDV!$Lu,DWQ!$LgB!tL/!$Lg7!tL-!$Lg%!tL2!$LgS!vx+!$LgLDV!$Lg,DWQ!$LYB!uL/!$LY7!uL-!$LY%!uL4!t:+!$LKA!t:/!$LK7!t:-!$LK%!t:0!$LKS!v^+!$LKIDWQ!$L=B!u:-!$L=8!u:-!$L=%!u:2!$L=2!sx/!$L=7!sx,!$L=&!sx-!v20!$KsF!v2+DO1Q!$KB,!$JiBBw!tx/!$Hv8!tx-!$Hv%!tx/!$E'-B|Q!$CL1!$BkF!u2+JO1Q!$B:'DZO3Q!$Aa8!$A?F!s{+IO1Q!$@f,D[QC7O2SD\O2SD]!$@2,D]Q!$?\'D\!$?\2!$5x$DS!$=iL!t8$!$=i8DS!$=iGDAQC<O2QC=O2SD^!$:W2!s8%!$:W'D^!$:W7D_!$:W/!s5$;PO2SD`O2!s^$`!$:W+D^O!$:W'Da!$=<+Da!$=<0Da!$=<FDAQCBO2QCCO2SDb!u64b!u61b!u69c!u61c!u6+d!u6&d!u6-b!u6-e!$<g7!y/+KO1Q!$<69D!$iK%!s1$QDZ!$<6QDS!$<6~!$<6~!$<6~oQDA!$<6$CIQ!#sx@CpQDA!#smBCq!sK+!#`$<Cr!sK+!#sW~!#sW~!#sWBDAO2SDf!#Zp'!,4NESDhQ!#sW4DAO3SD!,4U5SDjQ!#sEyDk!#sE>!x%'!#hTphQDjQ!#s3yDlQDl!#hB~!#hB'C|!v='!vb?A!sK+!tgp!#s$cC}!}sG~!}s~!}s1!#rjq!};ImQ!#rj'!},9nQ!#rX~!#rX8!}&ymQDnQ!#rFzoQDo!}&~!}&,D5!zO~!zOS!#r;l!#r,$!#99'!#kXHD7Q!#qq'D9!v6$!{%5Q!#qO~!#qO8!z~f!wUX!#p1D!#puD!#pSKI!ww4!wyH=QD>!#pI+!#p/+K!x,7!x3-!#os%!s+$!4RN$g!s+$!4Q{$i!s+$j!s+$!0PX$!&Fg$!#nk/!#v$%DAO2!}a70!#nv~!#nvH!vF$nf0O!'%$-1!#3R:!sT$e!sT$!t/G!sU$d!sUQc!sULi2o4C17!#8z$oi2p4C19!xm%pi2q4C2!sV&qi2r3C8!#K7$ri2s3C4!xE%!0U0$si2t3P18!tN$ti2u2P9!s2$u!#J1'!$@k$!#JW3i2v2P!#TT$v!#J]6!sR1w2P!t2%w!sR?!0Y^$x2UO!s2$xi2y4UPB!#w/$yi2z4UST!u5%zi2{3US!s3%{i2|3FRI!s3$|i2}3Pz!zu%}i2~3Pza!s3$~i303PinpB2130i315Pstr!zt$31i322P!xZ$32i333MO!s?%3i341T!s1$4i353MZ!s>%5!s9'63_H!vR$36i373HGR!s3$7i383_H!ul$38!v@D393_H!}q$39!sSE:3_H!z~$3:!sSE;3_H5!sS$;!sSC!xcD3<3_H4!ss$<!sSE=3_H3!sS$=!sSE>3_H!yf$3>!sSE?3_H1!sS$?!uwE@3_H!s3$3@!sSEA2_H!sR$A!zhD3B3Hfl!xv$Bi3C3HIN!s`$Ci3D4HOUT!s4$D!uDEE5H!zG%013E!tqEF3HPB!sS$F!sSEG3HHD!sS$G!sSEH3HPV!sS$H!sSEI2HW!sR$I!sREJ2HS!sR$J!sREK3Hsp!sS$K!sS=i3L2RF!wB$Li3M2Ch!s2$Mi3N2Cp!s2$Ni3O2Cw!s2$Oi3P3Hol!s}$Pi3Q3Hao!s3$Q!weER4Eout!sT$!|0FS3Ein!sS$S!ubET2Lh!sR$T!sREU2L!v5%U!sREV2Lw!sR$V!{+EW2HC!sR$!x<%=i3X2MF!s2$X!t8C!sL$>!sLH!}_FY3HR!tY%Y!sSC!wNC!sl$@!sLHA!xBEZ2Zs!sR$Z!sxHM!v/HN!sLHO!x/C!v{%i3[2MP!s2$[!w/E\2M!}E%\!tRH!#65E]3Hpb!sS$]!syHA!syE^3Har!sS$^!sSE_3Hsc!sS$_!sS'1!{X<`4El!3vk$3`i3a3Eh!s3%a!xxEb3Ew!sS%b!sS=i3c3HS!#;@$ci3d3HRZ!s3$d!t/Ee2H!#8&$e!u>+0!u>;f3Hs!t[%fi3g3Hlv!s3$gi3h4Hst!v[%hi3i3Hw!wc%ii3j3Hw!s@%ji3k3HRG!s3$ki3l3HDI!s3$li3m1X!s1$!4/T&3n2m!#<`$ni3o4reg!tH%oo").
Qed.

(* ===== the preset dictionary: +0x208 -> putShortMSB(s, adler >> 16) -> +0x224 -> putShortMSB(s, adler & 0xffff) -> +0x230 ===== *)

Lemma dict_a : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 < ds_strstart X < 2 ^ 31 -> 0 <= cs_adler (ds_strm X) < 2 ^ 32 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x204)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_putShortMSB) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw S /\ getr R 11 = zw (cs_adler (ds_strm X) / 2 ^ 16) /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0x220)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hss Had. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6u_strstart C172. pose proof (@zsl_adler s6u_segs _ _ _ _ _ Zs) as Z96.
  run 12%nat [false] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32)] [ds_strstart X; cs_adler (ds_strm X)].
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

Lemma dict_b : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= cs_adler (ds_strm X) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x220)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_putShortMSB) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw S /\ getr R 11 = zw (cs_adler (ds_strm X) mod 2 ^ 16) /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0x22c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Had. open_di HDI. open_hregs HRG.
  pose proof (@zsl_adler s6u_segs _ _ _ _ _ Zs) as Z96.
  pose proof (cell_low2u s6u_segs m (strm + 96) _ Z96 ltac:(lia) ltac:(lia)) as Z96_2.
  assert (RD96 : exists bs, rdn s6u_segs m (zw (strm + 96)) 2 = Some bs /\ bytes_le_to_Z bs = cs_adler (ds_strm X) mod 2 ^ 16)
    by exact (cell_read_at s6u_segs m (strm + 96) 2 _ _ Z96_2 eq_refl).
  pose proof (Z.mod_pos_bound (cs_adler (ds_strm X)) (2 ^ 16) ltac:(lia)) as Hmb.
  run 8%nat NoDirs [RVal (EVar 36)] [(36%nat, 2 ^ 16)] [cs_adler (ds_strm X) mod 2 ^ 16].
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

Lemma dict_c : forall regs m1 m X,
  DI m1 m X -> HREGS regs ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x22c)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_adler32) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw 0 /\ getr R 11 = zw 0 /\ getr R 12 = zw 0 /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0x23c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG. open_di HDI. open_hregs HRG.
  run 8%nat NoDirs NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ===== the whole header: +0x178 -> flush_pending(strm), the state hdr_stg X ===== *)

Lemma hdr_blk_w : forall regs m1 m X,
  DI m1 m X -> HREGS regs ->
  ds_wrap X = 1 -> 9 <= ds_w_bits X <= 15 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_level X <= 9 -> 0 <= ds_strstart X < 2 ^ 31 ->
  0 <= ds_pending X -> ds_pending (hdr_stg X) <= PBL -> 0 <= cs_adler (ds_strm X) < 2 ^ 32 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x174)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_flush_pending) : word) M s6u_rom)
    /\ DI m1 M (hdr_stg X)
    /\ HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0x250)) : word)
    /\ (forall r : reg, reg_in r (1%bv :: c_clob) = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hwr Hwb Hstr Hlv Hss Hp0 Hpb Had.
  rewrite hdr_stg_pending in Hpb.
  assert (Hp2 : ds_pending X + 2 <= PBL) by (revert Hpb; destruct (ds_strstart X =? 0); intros; lia).
  pose proof (zhdr_range X Hwb) as Hzr.
  destruct (init_blk_w regs m1 m X HDI HRG Hwr Hwb Hstr Hlv Hss) as (R2 & Hms2 & HRG2 & B10 & B11 & B1 & Hfr2).
  destruct (psm_blk R2 m1 m X (zhdr X) (zhdr X / 2 ^ 8) (zhdr X) ((waddr! (AddrU.f_deflate + 0x204)) : word)
              HDI HRG2 B10 B11 B1 ltac:(retok) Hzr Hp0 Hp2 eq_refl eq_refl) as (R3 & M3 & Hms3 & HDI3 & HRG3 & Hfr3).
  pose proof (psm_keeps X (zhdr X / 2 ^ 8) (zhdr X)) as (K1m & K1p & K1s).
  destruct (Z.eqb_spec (ds_strstart X) 0) as [S0|S0].
  - (* no dictionary: +0x208 -> adler32 *)
    destruct (hdr2_blk R3 m1 M3 _ HDI3 HRG3 ltac:(rewrite K1s; exact S0)) as (R4 & Hms4 & HRG4 & C10 & C11 & C12 & C1 & Hfr4).
    destruct (call_adl R4 m1 M3 _ ((waddr! (AddrU.f_deflate + 0x23c)) : word) HDI3 HRG4 C11 C12 C1 ltac:(retok))
      as (R5 & M5 & Hms5 & HDI5 & HRG5 & D10 & _ & Hfr5).
    destruct (adl_blk R5 m1 M5 _ HDI5 HRG5 D10) as (R6 & M6 & Hms6 & HDI6 & HRG6 & E10 & E1 & Hfr6).
    rewrite (hdr_stg_m0 X S0) in HDI6.
    exists R6, M6. split.
    { eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4|].
      eapply msteps_trans; [exact Hms5 | exact Hms6]. }
    split; [exact HDI6|]. split; [exact HRG6|]. split; [exact E10|]. split; [exact E1|].
    intros r Hr. frw Hfr6 Hr. frw Hfr5 Hr. frw Hfr4 Hr. frw Hfr3 Hr. frw Hfr2 Hr. reflexivity.
  - (* a dictionary: its adler, two more putShortMSB calls *)
    assert (Hp6 : ds_pending X + 6 <= PBL) by exact Hpb.
    destruct (dict_a R3 m1 M3 _ HDI3 HRG3 ltac:(rewrite K1s; lia) ltac:(rewrite K1m; exact Had))
      as (R4 & Hms4 & HRG4 & C10 & C11 & C1 & Hfr4).
    rewrite K1m in C11.
    destruct (psm_blk R4 m1 M3 _ (cs_adler (ds_strm X) / 2 ^ 16) (cs_adler (ds_strm X) / 2 ^ 24) (cs_adler (ds_strm X) / 2 ^ 16)
                ((waddr! (AddrU.f_deflate + 0x220)) : word) HDI3 HRG4 C10 C11 C1 ltac:(retok)
                ltac:(split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]) ltac:(rewrite K1p; lia) ltac:(rewrite K1p; lia)
                ltac:(apply byte3_of_hi16; lia) eq_refl) as (R5 & M5 & Hms5 & HDI5 & HRG5 & Hfr5).
    pose proof (psm_keeps (psm_st X (zhdr X / 2 ^ 8) (zhdr X)) (cs_adler (ds_strm X) / 2 ^ 24) (cs_adler (ds_strm X) / 2 ^ 16))
      as (K2m & K2p & _).
    rewrite K1m in K2m. rewrite K1p in K2p.
    destruct (dict_b R5 m1 M5 _ HDI5 HRG5 ltac:(rewrite K2m; lia)) as (R6 & Hms6 & HRG6 & D10 & D11 & D1 & Hfr6).
    rewrite K2m in D11.
    destruct (psm_blk R6 m1 M5 _ (cs_adler (ds_strm X) mod 2 ^ 16) (cs_adler (ds_strm X) / 2 ^ 8) (cs_adler (ds_strm X))
                ((waddr! (AddrU.f_deflate + 0x22c)) : word) HDI5 HRG6 D10 D11 D1 ltac:(retok)
                ltac:(pose proof (Z.mod_pos_bound (cs_adler (ds_strm X)) (2 ^ 16) ltac:(lia)); lia) ltac:(rewrite K2p; lia) ltac:(rewrite K2p; lia)
                ltac:(apply byte1_of_low16; lia) ltac:(apply byte0_of_low16)) as (R7 & M7 & Hms7 & HDI7 & HRG7 & Hfr7).
    destruct (dict_c R7 m1 M7 _ HDI7 HRG7) as (R8 & Hms8 & HRG8 & E10 & E11 & E12 & E1 & Hfr8).
    destruct (call_adl R8 m1 M7 _ ((waddr! (AddrU.f_deflate + 0x23c)) : word) HDI7 HRG8 E11 E12 E1 ltac:(retok))
      as (R9 & M9 & Hms9 & HDI9 & HRG9 & F10 & _ & Hfr9).
    destruct (adl_blk R9 m1 M9 _ HDI9 HRG9 F10) as (R10 & M10 & Hms10 & HDI10 & HRG10 & G10 & G1 & Hfr10).
    rewrite (hdr_stg_m1 X S0) in HDI10.
    exists R10, M10. split.
    { eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4|].
      eapply msteps_trans; [exact Hms5|]. eapply msteps_trans; [exact Hms6|]. eapply msteps_trans; [exact Hms7|].
      eapply msteps_trans; [exact Hms8|]. eapply msteps_trans; [exact Hms9 | exact Hms10]. }
    split; [exact HDI10|]. split; [exact HRG10|]. split; [exact G10|]. split; [exact G1|].
    intros r Hr. frw Hfr10 Hr. frw Hfr9 Hr. frw Hfr8 Hr. frw Hfr7 Hr. frw Hfr6 Hr. frw Hfr5 Hr. frw Hfr4 Hr. frw Hfr3 Hr. frw Hfr2 Hr.
    reflexivity.
Qed.

End Walk.
End FXG.
