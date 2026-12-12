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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefDeflateTrl1 RefDeflateHdr3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import CalleeKits6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import TreesRod6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import TreesApi6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import TrApi6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import DeflBlkApi6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import DeflKit6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import FlushPend6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import DeflSlow6u_8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import DeflSlow6u_9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Defl6uApi. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Defl6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Defl6u_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Defl6u_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Defl6u_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import Defl6g_M.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_Defl6w_2 () := KReplay.lz_vm "#$upC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t-U4D17b3D6U9DeflKit6u2DI!sod6uApi8DEFL_K6u!sui9!su$FR!sva8!sv%_15HREGS!w{25Logic2eq!x=/!z=4Z!w1X!x9@7ds_wr!{[@Z02!t|83and00C56Stdlib6ZArith6BinInt1Z2le!t{s9ds_w_bits!t}@1!tFs;ds_strategy!t&s8ds_level!u'zstart!wk>!sB=3powC9!tcT2E17BitsLib2BR!|A_6Segs6u8s6u_segs!#3miFd!ui=mu!wNt>ds_lit_bufsize!u;jRZ!|kxindow!#3jvprev!s~whead!s~wstrm!#4mx!xsZ!t$@<ds_hash!t'$!#9Q9x00I8!tET6CatSim6msteps00C!siU8PropExec4mkstK!#@_C!#At,!u7-4True!#8%W!#3V27s6u_rom!uA`getr!#5sX:SymEx2Expr2z!|zg>Ref!x{&Hdr34zhdr!#DB;4bool00!u1Y9!u1%Tac6reg_inK!t5<list!#Fa-!sF81K!tuA2!#9u`6BR_out!skY8DSLayout;dsl_scalars!sqb:dsl_arrays!xff9TreeM!s0$tree_len!toc9dsl_pendA!soY6MemRel9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!v8$ing_bufC!#G87notK!#NLB2!v2`5cell!xUc8p!#>$%!t{<3na!}u?!sE$!#H5f6ZIface7arr_len!sxrge!~[c6p!#@H$!sldhea!{/[Z!#47&z!#47k6p!#@o$!t_a9zsl_input!#=+^<DeflBlkApi6u:zsl_outA!#TkeKit6u6RZmisc!ssi3CST!ual5rod!u\k3GDo!#LC<sub!|gm3arr!#F=r8cs!y^&!u:<ad!#Nt<6of_natC!#6x;length!u+s:cs_out_!#LHu<cs_avai!{r$!#9a76eq_ind!yUi<region_facts!~sb6zp!#BS]!sl'5zp_in!uTi9dsh_flush!svi8!#?}$_iC4!zO&9micromega;ZifyClasses;rew_iff!y7$!x22Peano2lt!siB5mkrelI!#<u?!#_h34Znat5Nat2Z6inj_lt!#Mg72eq01!sb>9is_nonneg!}/<>pow_po!sN'I!#Nv<!#a]<:pow!sf9!u^,:comparison!sp>7!sL%eI!vr5:ZM!v},!s\$!xl$!#jZ=!#Kg$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#Q&A1!sxA=!sx0C!xo<4find!#:0;3fs!#7},5Lists7ListDef3nth!x;=prod!#TmW3D6S@!#?f,_free3ZRFK!t:A1!u;=sndC!#Zl?;bv_unsigne!#:Hd6uApi5dpu_S!sri8dpu!#`vZ!su66dpu!#:Rf!ss,za!#Hocp_zalloc!tdof!tdb8zp_zfre!#j%_!#vM'9frame_im!#9u82or!#z>`!#I&/6zrh_S8!#E`<modulo!t>l9zrh!za$8!syl7zrh_PB1!swl5zrh_O!su_4DS6u9ds6u_wrap!#Xn_4cell!t[d;!t[%_bits!ssd=!ss$!#y6]!su1:!su$!#y%Z!ti:!#xt@8leb_spec!#:6;8BoolSpec!#B~=3leb!#L:78!#L:$_r!~oew_24mhd!spi3hw!uD?tbK!#=Y96Forall02I!{1Y!#k,$8sidecond!#kuZ!sn+c_deno!#NRY!#lc+3mkE!#>L<app!t/c6NoVa!#cdZ!sm,2F!#oFc3F0'K!x'i5!snY!#s,,4expr02!snj1!uNj1K!$;Z?5Instr;branch_!sXZ3!#8Z_<cell_read_a!#Sp69SatDivModCZ_mod!#Q=%!s,&!#L1H1!#3#;9mod_small!#U;A9and_morph!sOB6eq_if!#n988!#Vg$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#WeDapp!#RfE5!w3I3!#Q0D7!#}l^3rdnC!|tc2ed!#rbC1!$D~:?!s<26BvBase=bytes_le_to_Z!voF7!#G375False!#W|A2!w'E2!tPF8!#;cB1!#:s_9scs!#:th=!t^%_of_rev!#^i73and!t~[!t7,7pins_okI!#7nh!#\NF!|?F!sIF4!{zevv!v\c8vb_go!#>\e8f!soj7rg!so$!#Ck_6!#kA$00K!slg!|ba7flat_ok!sk`6sok!sj\!wl-!v{&!wld;symex!#a1$!#Vog4dfCu!wt`9sym!$RY%1!#C[i8!snj7!snj<!snj4!snj3!snj9!$PG?!t4k=!snj:!snj;!snj5!#6%`sentry00I!}3j!#S]`3run!#4Kc!uH$!t]%!$ZV=N00!#k/@5bv_eq!#8K`regs!#8Kd_reg!#<Hdchang!$=PZ!sn-sr_pi!$@dZ!uJ&5sr_id!v5ainv!vyc4s_pc!sh`9mem!#GY^!v-+_log!zNA4BvWf!$#\9x!$NC`!#lg+HREGS_via!#b3;tra!xkb6s!$>D$!#U;:4lxor!#aZ=o!$OKd6szwrap!t3=di!#H'c:!$NM$_!$88X!#dh4:zhdr_mhdr0!#ag<orb!uK=eq!sC=8lt!#h]$!sH=eq!#i#A7reflec!$'iB3!#]IS4!#hIjf!tIT6!x&rf!#P%D5".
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

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
  ltac2:(KReplay.run1z (kr_t_Defl6w_2 ()) [] "#8@vp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006WS1Dg007fS1Ef2f1f0O<g0096S1F!s],5flush!s[$f4O5g00:AS1Gg00:[S1Hg00;9S1If2O1g00<QS1J!u\%3g00<oS1Kg00=JS1LQ1JQ11Q!ur%MO1S1Ng00=fS1Of3O1O2Q1LQ!s2%!sQ'!s%%!vR&PO1S1QO1S1RO2O2Q1KQ1Lg00?@S1Sg00?^S1Tf4!sp+!s2$!sp$!t@$U!s[,Q!sV$A:S1Vf5!sV+!s2$Q1N!sN3BSS1Wf6O1O2g00CoS1XQ!s7%g00DKS1Y!t3$!xK,Z!u5'!t{$[O1S1\O2S1]O2O2f6Q!whHQ1DQ1Ef9f8f7O<Q!ve$DhS1^g00EiS1_!tC'!s%+1!z-71!s/1!vl,`O1S1aO1!s$/S1bO1S1c!s<3d!t:71Q!sO5e!tc:1Q1b!sR1O1S1fg00G5!uv=O6S1g!vC1g00H>S1hg00H[S1i!sV$O1Q1UO2S1jf9f8O;!vK%J:S1k!w/M:f9g00KCS1lf8!xI$L]S1m!s2&N5S1n!s2&OMS1of8O1O?!y=$GQ!{m$PeS1pf8O1Q!t1$dsO1O3!sG/R?S1q!sG%q!sG-GQ1HQ1i!s?%!uG'O3O2O2!z/$S\S1rQ1>!s%$Kg00T6S1sQ1_g00U9S1tp,2fxf=g00V:S1uQ1<!wL11!wx-!y75Q!wX/vO1S1w!wp5xg00V]S1yO3S1zf;g00W9S1{O5Q!tN'0Q!tI31!s%12!s+1[!t43!t>/|Q!t9%}f;Q1{O5!vg&!#4E90O5S1~!w1'=g00XDS20!ta&5!ta'4O1S21O1!t&%2!v|%YES23p,1SO1O3S24!sl+Q!sg21!sg&5O1S26!sj&7O2S28Q23g00ZIS29f:!u9$3!sm<3!tN+:O2Q!wt9!s%/v!v=62;!si&<O3S2=Q16Q1!te$>Q1Gg00[`S2?g00\@S2@f0g00]GS2AQ2>Q2:Q!s/&2!s/'7!s/&!vJ0`O1S2BO1S2C!t:$!sJ4a!u>&g00]gS2DQ2>!zt$!s$&S2E!v}$^GS2FO3S2G!v,,2f1O2S2HQ20f?f1O2O3!#:i$i201rpB1120!{d%O2O2i211RpB0121O2f0Q1^Q1_Q1dQ1eQ1fQ!#3#2Q1jf;f:!~c$Q!~^O=f<Q1lf;O1Q1m!s,%n!s,%of;!~J0Q1p!s?%!~E6Q1q!sB%!~@7;!~@7!tvS>f=Q1lf<!tv%!s,$n!s,%of<!tv4<!tv><!tv;<!tv5Q!#41,Q1s!wI$!~W&AQ1zf?Q!~k3}!s:&!tC&!}U$!|m08Q23Q29f>!|@,2=!zP$!yB+!y9$C!y9/!y43!y//!vcN@f?Q1lf>!vc%!s,$n!s,%o!t^$!vc1?!vc>?!vc;?!vc7!s{-@!s{>@!s{;@!s{3!w^>EQ1zfC!w^6C!w^IB!w^BG!w^K!uh'B!uh>C!uh;C!uh5!s]-D!s];D!s]1!vE>IQ1zfG!vE6G!vEIF!vEBK!vEQqfF!uJ;G!uJ1g00^g!#5bCIfHf=!#Dn&_lS2I!sY/fI!sR'fHO8!sK%a7S2JQ1_!sB%fHO4!s>%bAS2KfHO1!s5%cXS2L!sM'p!sM,daS2M!tY+fI!v9$g00ehS2N!sz%g00flS2O!vT&NfIg00h4S2Pp,1pO1Q1jO3!#=_$iAS2Q!uy$A!sw&0O1g00iZS2RQ1@O1S2SO3O1S2TQ!sP'!w:$1Q!s?%!#9Q&21x!wD$!wB+O!#6}'!v22J!v2+I!v2$Q!v,%!s=$fI!u^$Q2KfI!v$$Q!u{%J!sV&!sC%!uv-J!u[+!sf$Q!ul-JQ!ug3Q!u;/L!u;4!u65!{>>NQ1zfL!{>6L!{>IK!{>BP!{>J!v{2L!v{+K!v{/M!v{$L!v{+L!v{/M!sV$L!v{5M!vj+M!v{3M!v{AO!v{H!tl'N!tl$M!tl+M!tl/N!tl$M!tl5N!t[+N!tl3N!tlAP!tlD!xg>RQ1zfP!xg6P!xgIO!xgBT!xgK!vY$P!vY$O!vY+P!vY/Q!vY$P!vY5Q!vH+Q!vY3Q!vYAS!vYF!tW$Q!tW/R!tW$Q!tW5R!tF+R!tW3R!tWAT!tWB!x0>VQ1zfT!x06T!x0IS!x0BX!x0KKfS!vD/U!vD$T!vD5U!v3+U!vD3U!vDAW!vDD!tK'V!tK$U!tK5V!t:+V!tK3V!tKAX!tK@!wg>ZQ1zfX!wg6X!wgIW!wgB\!wgK!v8$X!v8$W!v85Y!v#+Y!v83Y!v8A[!v8B!t61Z!s}+Z!t63Z!t6A\!t6>!wF>^Q1zf\!wF6\!wFI[!wFB`!wFK!u{-\!uj+]!u{3]!u{A_!u{@!sh$^!sy3^!syA`!sy<!vt>bQ1zf`!vt6`!vtI_!vtBd!vtKNf`!uf3a!ufAc!uf>!sf$b!sfAd!sf:!vL>fQ1zfd!vL6d!vLIc!vLBh!vLMd!uSAg!uS:fV!#S:OgffQ1lfeO1Q1m!s,%n!s,%ofe!#S:%g00j<S2UQ1_fgg00k?S2V!ti'!#^<$g00lGS2Wg00lfS2X!s8$mES2YQ1HQ1lff!#k/%nWS2Z!s:/O7!vK$!t'+oiS2[!t''ZQ2W!s%$X!#^a$\Q!sw&m!sc%Q!sr&m!sr810oS2]!sr-!se+n!se1n!se-g0125S2^!sj'3@S2_!sj%!v`&1SQ1o!sX$6!sV%4FS2`!sV$!sH$!sD'4!sD%5OS2a!sA23!sA%6cS2b!wrMhfg!sg'<g0180S2c!sK$!vk&!u~&!uF&!sQ'5!yw,!#3/?kQ1zfi!{a6i!{aIh!{aBm!{aK!x,$iQ!yy3!xv'!x2'l!t@$!x2+!s5&!xq/jQ!y`0!yS-i!yS1i!s`6!yN:!s`0n!s`0^!s`&!yD7i!yD&Q!y?%j!x|+i!y?&Q2a!s<2!vh%!y5Nkfj!sb'<Q!y0-i!y0%!s,$!u$$!sL'!y02!us'k!vU<j!vU1j!vU3k!vU<!s`0n!s`0^!s`&!vU7j!vU1k!v?+j!vU-!s<1!vUTlfk!sb'!vU0j!vU%!s,$!u$$!sL'5!|]HoQ1zfm!|]6m!|]Il!|]Bq!|]Pm!xB<l!xB1l!xB3n!xB<m!xB1m!xB3n!xB9m!xB1n!x++m!xB-!s<1!xBTofn!sb'!xB0m!xB%!s,$!u$$!sL'5!{o7o!uq<n!uq1n!uq3o!uq9n!uq1o!u[+n!uq-!s<1!uqTpfo!sb'!uq0n!uq%!s,$!u$$!sL'5!{3FsQ1zfq!{36q!{3Ip!{3Bu!{3Pq!w^<p!w^1p!w^3r!w^9q!w^1r!wH+q!w^-!s<1!w^Tsfr!sb'!w^0q!w^%!s,$n!s,%!sL%5!zO0!u5$s!u59r!u51s!tw+r!u5-!s<1!u5Ttfs!sb'!u50r!u5%!s,$n!s,%!sL%5!ykDwQ1zfu!yk6u!ykIt!ykBy!ykK!vz$u!vz9t!vz1v!vd+u!vz-!s<1!vzTwfv!sb'!vz0u!vz%!s,$n!s,%!sL%5!y/-!te$w!tO+v!te-!s<1!teT!wh$!sb%!te0v!te%!s,$n!s,%!sL%5!x_B{Q1zfy!x_6y!x_Ix!x_B}!x_K!vR$y!v<+x!vR-z!s<+y!vRW{fz!sb'!vR0y!vR%!s,$n!s,%!sL%5!x7+af{!tJ+z!tJW|f{!sb'!tJ0z!tJ%!s,$n!s,%!sL%5!wt?p+01@Q1zf}!ww6}!wwI|!wwAp+01B!wzKaf}!v=+|!v=V!uF$f~Q1of}!v@3}!v@%!s,$n!s,%!sL%5!wb&!t5QA!vZ&of~!t83~!t8%!s,$n!s,%!sL%5!wPADQ1z!vM$!wS5!s=,!wVC!tj$!wYEF!wYK!v4QC!tw&o!tU'!#z]$19:S2d!sG$O1Q1K!sz&!s6+Q2Mg01:IS2e!t1@!t#&BO1O8!vP$!si%!u`%N!s3$g01;SS2f!s\'O2S2gQ1DO!#YS2p+01E!#d[@!xB,!ty+m!s0+n!s0+o!s0&!xNCH!xN&F!xN9F!xNLE!xNEJ!xNG!sD%f0Q!wb%E!wb2F!wb'Q!w]IE!w]'G!sd%!w]-FQ!wK=H!#i$B!t`,G!t`RF!t`'H!sd%!t`-G!t`>I!#fU>!y'1G!y'+G!y'+G!y'+G!y'EL!y'&J!y'9J!y'LI!y'EN!y'O!w<,I!w<RI!w<'K!u8$!w</J!w<>L!#jkB!tNKJ!tN'L!tS$!tN/K!tN>M!#hX<!xb1K!xb+K!xb+K!xb+K!xbEP!xb&N!xb9N!xbLM!xbER!~gQ!w&KL!w&'!vu$M!w&/N!w&>P!#l\Ap+01O!sf>Q!#l\:!wh1O!wh+O!wh+O!wh+O!whET!wh&R!wh9R!whLQ!whEV!whQ!vB$Q!vB>T!vBIR!vB+R!vB+R!vB+RO1O5f0!sZ2S!sZ+S!sZ+S!sZ+S!vv%!u}%H!#fA'!tb$O1O2Q1hQ1Z!$>G,2S2h!vc&!sX/m!sX-!sR+!sM5n!sM-q!sM2g01<0S2ig01=>S2j!tp&TO!v9$!s5$!sW&1S2k!t'-g01>WS2lg01?4S2mg01?TS2n!sA%@4S2o!sr/O2O1S2pg01AOS2q!sA/S2rO2Q2lQ2mQ!sf$Q!sa%!tF'O2S2sO1S2tQ!s_%!s?/u!ta&LQ1SQ!so$1LQ2tQ2p!y1,!#IOBY!{&&W!{&9W!{&LV!{&E[!#D}I!y05V!#Zl$!xv<W!xvIW!xv9Q2iQ!xl+W!xl%!x]/!wf6!sO'!xI%vQ!xD+!s<$S2wO2Q!wf2w!wf,v!wf1!uH7X!uHIX!uHFX!uHKX!uH,x!uH,!#vo%y!uH5y!uH,x!z-K]!z-&[!z-9[!z-LZ!z-E_!z-Wm!t''!wDF[!wDF[!wDK[!wD,z!wD,!s<$S2{!wD5{!wD,z!yd>!tw$\!twF\!twK\!tw,|!tw,!s<$S2}!tw5}!tw,|!y;Ia!y;&_!y;9_!y;L^!y;Ec!y;Wn!t''!vsC_!vsK_!vs,~!vs,!s<$S30!vs4!s9$!vs&~!xj2!tN/`!tNK`!tN+31!tN,!s<$S32!tN52!tN+31!xAGe!xA&c!xA9c!xALb!xAEg!xAM!vJ/b!vJKc!vJ,3!vJ,!s<$S34!vJ54!vJ,!$`c-!t/=d!t/,5!t/,!s<$S36!t/56!t/,5!wQEi!wQ&g!wQ9g!wQLf!wQEk!|lQ!v'7f!v''!v$,!s9&!#3o2!sE'g!sE&!|-&!sx4!sF&!s&$2!sf6h!sfBh!sf,!w0Am!w0&k!w09k!w0Lj!w0Eo!w0K!ub1j!ubBk!ub,g01BlS37!#5^,lp+01!#~v$1H!#w:$p+01n!$1%;f0!$0t'!v?$!t&$7i231z!tr$3frQ2hfEO6!st,m!$1w=h!su0!$$A&!tr0m!t7+!tr0o!$%>1!th,!sW$!#}_%!tc&o!#>J+fB!tj/n!$&+2!sN+!st0m!tg7n!t6+!tg/20!#zr1!tg,!sW$o!tg0l!#9v+f?!tg/!$$@3!sN+!st0!u]&g01CH!#fBB!$vQ'ra!#fO-,2HHO<!zv$!|X%D!sD$!yj$!sN&YQ!%%&+[O1S38O1S39O2S3:O2S3;O2S3!si/Sp,1SO2S3=!zW$l!#w&$!$~y:!s+$25!zh$!s$2S3>O2Q!t4%?O2S3@!t4'X!{m$!yo&!{g&l!z$,2h!s^&O2S3A!ti/!x`+!s[,[!s[7B!s[1]!s[3!we+!#RN$!#?,'2!sj-C!sj1P!sj3!$C],!s[,D!s[1!#zj%O2S3E!s^'_!|^-!vq/P!vV,FO1S3GO2S3H!v^&IO2S3J!t'/g01D[S3K!y<$!tf-!s8+Q2uO2S3L!tj+M!sb/EaS3N!sb+S3OQ1X!se$!s;'!|8&2k!v30PO2S3QO2S3RO2S3!y>$TO2S3UO2S3VO2S3W!#7~$3<Q3W!#7I?25!#7I$23!#7I7!s=&!#7IE22!#7IC27!#7II!u,&KQ3@Q3V!u6A9!u6&7!u697!u6L6!u6E;!u6K!u,%KQ3AQ3U!u6A=!u6&;!u69;!u6L:!u6E?!u6K!u,%KQ3BQ3T!u6AA!u6&?!u69?!u6L>!u6E!${0J!u,&KQ3CQ3S!u6AE!u6&C!u69C!u6LB!u6E!$x`J!u,&KQ3DQ3R!u6AI!u6&G!u69G!u6LF!u6E!$wQJ!u,&KQ3JQ3Q!u6AM!u6&K!u69K!u6LJ!u6EO!u6K!u,%KQ3MQ3P!u6AQ!u6&O!u69O!u6LN!u6ES!u6KMQ3Pg01Ff!#@ad!#?s$!sN%O2S3XQ1L!s6'Q1J!%7[$3YO2S3ZO2p+02B!$Y+N!uM$p+02R!#FA$2Q!#j[&!s0%n!s0+o!s0&!%,R$!#D\'S!$R<D!t,$O1!$@]+!s8,!$Hm,!ss&!$IR8!si4m!si>!$B08!si4n!si3^!si,!$<-5!sT'!$<1+!sR$!sI$!sE-!yt$2a!sB8!ys%!$-&O2T!t`%!sk,<!#oT02!#p0'2!#p0'2!#p0'!sX$!$Y,Ip+02W!|\&U!|\9U!|\LT!|\EY!|\J!xI+U!z%IT!z%4T!y>6V!z%?U!z%4U!si9!z%=U!z%4U!z%6V!z%<U!z%4V!ye/U!z%1!sB4!z%WW!t`%!sk,!z%3U!z%+U!z%+U!z%+UO!$Y~:!t'$!w6?V!w64V!w66W!w6?V!w64V!w66W!w6<V!w64W!vr/V!w61!sB4!w6WX!t`%!sk,!w63V!w6+V!w6+V!w6+VO!$Z_Ip+02[!~7&Y!~79Y!~7LX!~7E]!~7SY!y2?X!y24X!y26Z!y2?Y!y24Y!y26Z!y2<Y!y24Z!xn/Y!y21!sB4!y2W[!t`%!sk,!y23Y!y2+Y!y2+Y!y2+YO!$[O8!t%$!vI?Z!vI4Z!vI6[!vI<Z!vI4[!v,/Z!vI1!sB4!vIW\!t`%!sk,!vI3Z!vI+Z!vI+Z!vI+ZO!$\#Gp+02_!|S&]!|S9]!|SL\!|SEa!|SS]!xE?\!xE4\!xE6^!xE<]!xE4^!x%/]!xE1!sB4!xEW!t`&!sk,!xE3]!xE+]!xE+]!xE+]O!$\f6!t#$!u\<^!u\4_!u@/^!u\1!sB4!u\W`!t`%!sk,!u\3^!u\+^!u\+^!u\+^O!$]5Ep+02c!zy&a!zy9a!zyL`!zyEe!zyK!wX'a!wX<`!wX4b!w</a!wX1!sB4!wXWc!sp$!sk-!wX3a!wX+a!wX+a!wX+aO!$]k4!s}%!tj-b!u-1!sB4!u-Wd!sp$!sk-!u-3b!u-+b!u-+b!u-+bO!$^4Cp+02g!y^&e!y^9e!y^Ld!y^Ei!y^K!w&'e!vf/d!w&1f!sB/e!w&Zg!sp$!sk-!w&3e!w&+e!w&+e!w&+eO!$^d/!sx%!te-f!teZh!sp$!sk-!te3f!te+f!te+f!te+!%&9%!xgAk!xg&i!xg9i!xgLh!xgE!%&>K!va$i!va/h!vaZkp+0!$&g&2i!va6i!va+i!va+i!va+!%#j%!tGVl!v{&!sm$j!tG6j!tG+j!tG+j!tG+j!$I\C2o!x$&m!x$9m!x$Ll!x$D31!x$K!vCQn!tw&o!tU'<!tS$d!sB$O!$Zn/!s6&!$OJK2m!$OJ%2!s4$n!uV&N!s3$!$KF<30!$_;M!tb%m!s0+n!s0+!tB&!x2C33!x2%31!x28!s=&!x2F30!x2E5!x2G!sD%!$_;&30!wK131!wKQ!te$8p+032!sd%!wK,31!wK>3!$_;K32!t`R1!t`'3!sd%!t`-2!t`>4!$_;K!t`%m!s0+n!s0+o!s0&!y'C7!y'&5!y'95!y'L4!y'E9!y'O!w<,4!w<R4!w<'6!u8$!w</5!w<>7!$_;i35!tN'7!tS$!tN/6!tN>8!$_;I36!xb+6!xb+6!xb+6!xbE;!xb&9!xb99!xbL8!xbE=!~gQ!w&K7!w&'!tV&!w&-9!w&>;!$_;D3:!sf><!$[wG3:!wh+:!wh+:!wh+:!whE?!wh&=!wh9=!whL<!whEA!whQ!vB$<!vB>?!vBI=!vB+=!vB+=!vB+=O1O5g01H6S3[!#=}B!#uW=!%L_&!s%%\O1S3!s'$]O1S3^O1S3_g01IES3`g01J0S3aQ3_!sV&3_O1S3bO1S3cO2Q1XQ1J!&'|$3!&7S$8O1S3eO2S3fg01JHS3gg01JmS3hQ1HQ3aQ2mQ1Xg01KLS3iQ3_Q3dg01KnS3j!sH$dO2Q3cQ3eQ!s7&!st$kO<g01LHS3l!$?q13!$&@$2S3mO1!$53&mQ3!$=q$3lQ2sO1S3n!sA'tO2S3og01LmS3pQ1ZQ!$9h$q!$8J%1ZO2S3r!sU&39!u]&SQ3:!xc'S3s!s/'t!sN&!s\%ug01MUS3vg01N1S3w!t,%f1O3pB0000i242Ha!yY$4S3xQ3uQ3v!t9'!t-+!y4$4S3yQ!to%1\O2S3zQ!td+1\!td+1]!td,{!s/'|!t#&!tO%1\!tO,!tI'}!tI0!sk,!tI'~f1Q3jg01NUg01O;!uZ'O2S40Q3reS41O1S42Q3{f4Q!s3%3Q3sQ2Dg01O\S44O1g01PHS45Q!s3'hS46Q1H!s3$QFS47!s3+dS48g01RHS49!s;'S3S4:g01SRS4;Q4;g01T2S4<g01TRS4=!$e-$U=S4>!yQ'S4?g01U`S4@Q!s<&eO2S4AO4g01VGS4BO7g01VgQ!t6&Q4<O2S4Cg01WIS4Df0f2Q3jQ2?g01X;S4EO2S4FQ1G!s9&[f0f2O2Q4EO!zy$YGQ1HQ1Sf1O3S4GO4S4Hi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q3ff0i287__arith!s<$8i296__sat5!s6$9i2:!s6%3!s6$:i2;!s6%2!s6$;!s<'<!s<%4!s6$<!sb'=5cstr0!s5$=i2>4cstr!s4$>O4O>Q2N!#3U$g01YfS4I!uK$Hg01ZCS4Jg01Z_S4K!s<%O2S4LQ3_g01[?Q1D!#41$2sp!#460O6S4Mg01\KS4N!s`%!y^$SO4S4OO4S4PO3g01\kS4Q!sF&4PO3!#6C$1KQ1L!#]Y'g01]HS4RQ1<f0O2S4S!{i%4SQ3H!zV%Tf4f1!&Jp%2S4UO2i2?2Hx!{Z$?!s+$2Q1=Q4!#7D0B!#7D0!sQ$1122Q!#6e`3bQ3`Q3a!s/$!#6',PO1S4V!zU&WQ3gQ!#5q0Q3iQ3bQ4V!#5V%4V!#5g+kO<Q!#5W4@!#5W%4X!#5W-4!#r@$3nQ3oQ3qQ3tQ3xQ3yQ3zQ3|Q3}Q3~Q!}v$Q!}o'!}]$Q!}e&Q!}`&Q!}[&Q48!|A,:Q!}G$Q4<Q!}=$!|z&!tz$4@Q4AO4Q4BO7Q4CQ4H!{l%!{`%!{W&4Wf!zI%8!z^%!zz%!{-/!z|/!zs%!zk6Q!zf'Q4JQ4L!vW$MQ!yr%YO3Q!ym,Y!ym1!$Ea+!y_/L!y_%Zf6f1Q4U!#>'%!yQ/Z!yQ0D!yQ:g01^2!yG3HPO4!#7[$p,1SO2g01_>!sK=!$Hp,g01`M!sP83Og01aZ!sl9!$L<%g01bgS4!#rs$!y&$1XQ!s5+!$ND,;O1S4\O2S4]O2!tD$d0!t$Ce=S4^!t$1!s5'Q!sm+fE!|WSp,2HFO:g01gT!$Kc&!%6T&!$OU49!{g$!s$$S4_O1S4`O2S4aQ4`O2!sW4!s%5!uo$!&P73O1S4c!uL%L!skF!s%$3F!sl5!s$'Q4a!v-&gnQ1D!v'/!#683p,2HLO8!z$$Hg01i>S4dp,1S!#3>%eQ1SO3g01i^!sqPQ4d!$OL+!sq%f!sq'k1!sqLX!$Q,0g01lB!scQ!$P',p+03J!&M{:p+03OO5!#IA,0p+03P!&J1%3e!&KY$4gO2Q!&Mg+!sU;1Z!sU&h!sU$!yj+!{\%iO1S4j!sd>N!sd&k!sd&!}W'1S4lO3!sZ9!yN%M!sL%m!sg&n!t|&!$>~%!&FkCp+03R!#Lo%P!#Lo8P!#LoK!&0wAp+03!&0zJ!uh/RQ!wKBSQ!w=$!w$7SQ!vr$!vd4SQ!vI<!sg1T!t&=T!t&:T!t&9!wKAV!wK&T!wK9T!wKLS!wKEX!wKVV!u~=W!u~:W!u~;!se1X!se:X!se7!vcAZ!vc&X!vc9X!vcLW!vcE\!vcVZ!ua:[!ua7g01mQ!s\$!#4n'+03Yp+03=O5g01n\S4o!#vH$3Z!$c:32BO1S4pO1S4qO1S4rO2S4sQ3]Q1I!so$O1O5!$gF%!s8%ZO1Q1HQ!sz+\Q!sV$f0O5!uF$3f0!$Bf&!vB%6!sR,[!sR%!sF'!tn$o^!sl$!u4/[p+03?O5!t3/!$eC31Q21O1S4!%^c$1S4uO2S4v!t,$O!sl$!t/%20kp+03]!t//\p+03@!t//]!$fL71!v>&!&aQ'S4xO2S4y!t4$T!sq$!t4&2:p+03^!t4/]p+03A!t4/^!u=74p!t+,zO2S4{!t+$V!si$!t+&3Fp+03_!t+/!vU$B!t+/_!t+8t!t+,|O2S4}!t+$W!si$!t+&4US4~Q1Z!uI&_!#<B$257S5!$qO$!s@0Q1X!s5,Q1Z!sR%[S51!sO2O3Q!s:/`!$3s$?Q!s{2a!s{1a!s{&!}zA!$$?%3!$$?83!$$?K3!$$?D3!$$?H1!uK0b!vb&68S52Q1Hg026VS53g027`S54!zb&cO1Q2?!sF%8iS55Q1S!wc&!#D%%!&dj&Sn010!s#$20000O2!}=%!vC@h!vC&f!vC9f!vCEf!v;$S56!v>?j!#c5H0123g029FS57g029gS58g02:oS59!{$&dg02<5S5!|Z$fg02=9S5;Q1HQ2AQ1H!{C$!s0$Q4i!s9'!$XB%!s=%!#E2'!s5%!wR%c!s6,O!s62!w0'Q2DQ1HO!&fH,O3O3g02=VS5<!s0$>]S5=g02?`S5>O4S5?O3S5@g02@dS5Ag02AlS5B!#ce0!s%^3cO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[Q4rQ3]g02C4S5\!#7X'1S5]O4S5^Q2AQ!x-$D<S5_Q2Fg02EDS5`Q5]Q5\Q1SO1O4S5a!sO%Q5AQ5[Q4uQ3]Q!vD5!tC%bO1S5!um$dO1S5eO1S5fO1S5gO4S5h!sp1x!sp&!sM%iO4S5j!sH'_Q4Eg02F6S5k!t^$!sE$l!sg1|!tY,!t4%mO1S5nO4S5oQ2DQ58!{b%pO3S5qO3S5rO3S5sO3S5tg02FhS5u!zw'!#:w0!s-'f8Q!~\$!s>,H!|K$!s7+f0O3!|$%S5v!#YQ5!%1I%S5wO1S5x!#YT+5w!s>%y!#YW$g02H2S5zp!#Na'5{Q!$zD$!s7+|!s4&4e!#eC,000S5}!#Z>0pQ1Z!#KY$5~!#fr+4!#fr+4!#fr+6!sk'61!#fr/4!#fr462!#fr/4!#fr263!#[a/5z!#P8164Q3EQ!u=,f!u=265f2!#g/$66Q3{f5!s3&7Q60f8!s3&8!#\Xi!{v'2S69g02HcS6:Q69!#\eB!xk0!sk+3!#\z&i2@7!#e$$!s]%@i2A!s7&!#eJ$Ai2B!s7&1!s7$Bi2C!s7%1!#]<$Ci2D!sH&!s{%D!sN'E!s=&!#f+$E!sv'F!s=&!#f,$F!tF'G!s=&!u0%G!s+$=S6!#^[$>Q4d!u<,!#Z_$hQ3eQ2mQ3]O1S6<O2S6=O2S6>O2S6?g02IJS6@!s\+6>Q3`Q1!$~M&!vn-A!#c0&!sM%O2S6BO2S6CQ1KQ!sD1!tI/1UO2S6DO2S6EO2S6FO2S6Gg02ImS6HQ6AQ6B!s+$Fg02JVS6I!s4$AQ3jp-0Q6AO2O3Q3gQ!#gN%XQ1Hf0!#_a&X!s=%g02K<Q1X!#fb$O1i2H1y!sJ$H!sP%S6J!xM3!#dv%!uX+Q6>Q6Eg02KZS6!#iG%!s%1Y!tI0!s19!$O+$H!t'%g02L@S6L!ts+LcS6MQ1Y!tv&4O2i2I1m!sc$Ii2J1n!s1$J!v]$Z!tp'ZO2Q6=Q6DQ!tf9h!tfFh!tf/Q!ta'Q6MQ1h!t\,!tW%!tR&3e!#h'$Q6<Q1Ug02MG!#hb%!s%%2mQ2m!t>:3h!t8&2mf0O!#?N&2Q3]Q1U!uN'UO2O<OBOBS6NO<O6S6OQ5xQ!#6;&Q5{Q!#5Z7!yd%P!#5Z+6D!#5Z'6E!#5Z+Q!s/'R!#5Z/6D!#5Z4S!#5Z/!sk,!#5Z&TQ5~Q61Q62Q!#5f164Q65Q66Q3{Q67Q60Q68Q6Qf;!#50%U!#50Eg02MlS6V!#558!#5LESO2S6Wg02NPS6X!#5G-!sc?69Q4@g02O7S6Y!st-ZO2S6ZQ10Q1:O1O3S6[!sv&!#6A>!~c:J!sk$S6\O2S6!'9%$!#6T'K!#4{%7!s7$K!#5:$!#5W$!#5t$!s+$C!s+$D!s8-E!sJ-F!s\-!#5e$Ki2L!t#&!#m\$L!s+$=S6^!s/$>O4O3O6O8Q1rQ45!&qm$6_Q6_!#H4&?Q6_O1S6`g02OZS6a!#?5%eQ23Q2lg02PZS6bQ!#G7$gQ!#G2dd!#G21d!#G21d!#G2:Q5<O3Q5=Q5>O4S6cQ5[O2S6dQ4rO2O1Q3]O4g02Q^S6eQ6_f0O2S6f!#Wh%Hg02R@S6gf0O1Q6bQ6cQ5]O2O3O2i2M2bs!|-$MO2eQ!#J'+Q5?Q5^O4eQ57Q58Q5@Q5aQ5s!}rB!|OP!|BHS=S6h!|BU69Q6:Q6W!{:&S6iO6S6j!#>[JSO3S6kg02SaS6l!#3i&m!#tf/!{'e=S6n!s/$>!#s`&HQ6b!wA$]O2S6o!s4'!#II%2O3O1!wl4a!wl1hQ5rQ!#GC-!#Z5,cO1!s0,f7!#GG&!sB,!#GI'!z_'!#GK+!xhr1H!xk3g02T>Q1Hf1O2S6p!#D@Gg02T\S6q!u&$3O2S6r!xf$r!#D;Ai2N4__x1!uQ$NS6s!uq+f0!ui%1!s>$tf0!v&%41O1O!#C}$!xll!s+$!#CU$!wH+6>O2Q6@!s80!#C30!s?'O2S6uQ1X!sc2S6v!#f?$!sC4EO2S6wO2Q6HQ6uQ6v!s+$wQ6I!s/$u!#Bk&u!#BkA6J!yd7!#>-&!tm,!#BJ$Q!#>5$!yTB6PQ6RQ6SQ!#<sTQ!#<l$!yf5Q!yZ,g02U?S6x!y_8!#=%]NO2S6yQ6X!z0,S6z!#4HArQ6X!sg'RO2!s^+{O7Q2RQ4;O1!tbX6W!tW2|!tWD4@Q!#>5,S6}O8!|@;!|8'~!u-$!zL%Nf0O2S70Q1Lf0!uC$S71O!%XM+!~$$72Q1Xf1Q!#>V$S7!#]B-NS74!|p+4O1p+040O!#M;$!|u%!#>nk!s+$!#>c%!s+$!#>`/!#>X-6`Q!#>K2Q6dQ4u!#<Z'Q!#<K+Q!#<F0g!#<F$!#<@;h!#7R0jQ5q!#7R/!#iS,!|l$!s0'f6!#7R&T!#7R4T!#7R~Q3sQ6sQ!#5`$T!#5`~!#5`$T!#5`3T!#5`:T!#5`+75!#i;+!#5`'76!zJ%!sC4EO2S77!#5`$75Q76!s+$7Q6I!s/$5!#5`%75!#5`E!wr5!#5`&T!#5`~!#5`ZQ!#5[P!#3JE!#4{+U!#4{+78!#4{-!#3]D79!#3],S!#3]$:!#3]%UO2S7;O2Q!#3A2<!zQ+!#3A$3o!#3A~!#3A^x!#3AEi!#3AAj!#3A0lQ5p!#Bq~!yOK!y5AZ!#:1/!y$+!#QhD!s[,!yRC!yO$LQ1Z!yL%=!#QU,f1!#U9/N!#4q-f>!yC0!#4sl1XQ!#I/+iO2!x96l!x91!#ih'!#8Y/!#xz,cO1!s0,f4!#8Y&!sB,!#8Y'!#PV&!#8Y~!#8Y$W!#8Y~!#8Y$Wp!#8Y2!s8-!#8Y0!#w\+S7!wI$!sc1S7?!#8Y%!sC3EO2S7@!#8Y%>Q7?!s+$@Q6I!s/$>!#8Y&>!#8YE!wr5!#8Y&!#yK,!#8Y~!#8Y~!#8YF4@Q!#\R$!#\G%[O1O3!#8a'A!#8aQB!#8a%7:Q1Xf0Q1]O2S7C!#8W5D!zO+!#8W%m!#8W~!#8W^|!#8WEn!#8WAoO4eg02UcS7E!#3I$O2O6!s$,g02VDS7F!s[/!#v{%^Q5tO3O4S7GeQ7Gg02WKS7H!sB$!t3'eQ6c!'dk$58Q5o!s/'!#wg'!#x7'!#xb'!#y]'^!#wa+O3S7I!#]V&S7Jf0O4Q!tb+eQ6cQ7JO4S7KeQ7Kg02XYS7LQ1!$61,hQ4gO2S7M!$>V=hQ4hO2S7NQ4jO3S7O!sG6kO2S7PQ4lO3S7Q!sG6nO2S7R!$7B1S7SQ3vO2S7TO2S7UO2fEQ7LQ7OQ7UfA!s1$QQ7Tf=!s1$SQ3vf<Q1yO4!s$%!t6,!u7$Q!#b$'h!#b$ee!#b$1e!#b$1e!#b$H7VQ5[O2!vw17N!t}&7VQ5BQ5bO1S7W!sL4P!sL1dO1S7X!sL4R!sL1cO1S7Y!sL&3!&?Y'S7ZeQ7Zeg02Y4S7[Q7V!vH%2AQ4K!#[,$Z<S7\O2S7]Q!$[V$7\Q3eQ5[O4Q2AQ!s=/1ZQ7W!s=6NQ7X!s=54mQ7YO4Q2DQ7]!vN,S7^O3S7_eQ7_Q7LQ1KQ3=Q1X!$9_4!s%~!s%K4!'zt1!s$3S7`!sGA!s$ES7aO1S7bO2S7cO2S7d!xU$!#<p&4iO2S7eQ1XQ4iQ!sM%fO2S7g!sM&3X!v[$!{B&3dO2S7!}q$i!sG'EQ1X!{U,!si%jO2S7k!t80!{h%f!#>&$l!#O@+f!#xD$7`O1S7mO2S7!~6$o!sc1O!sc-p!#^_+fO1Q!s[%qO2S7r!s[1W!s[-s!#?#+!s[,tO2S7u!#36%!s'$wO2S7xO2S7yO2S7zO2Q7LQ3=Q7c!$,A5!&3C%S7{O1S7!$&D&2mQ7{!s>%}!#CGjp-0!#>Tqg02[D!sB7f3O6S7~O7S80!#>7+|O8S81!#>:@i2O4__p!#et$OS82!u+&1KQ7:f1O2S83Q7!#IQ/!s+$OS84f0Q3?p,1S!&,a$!$'A$!#Etr7|Q!wY~!wYb7~!#jQB[hS85Q!#C:%!$oO$!#F^$6X!#CG/3!$6D$86!#aY+8!#O'JrQ!$pT'!~%$88!#D7&89!#D&B!xf':!xf+!$C$$2lf0Q!&0L'O2S8;!#b:$!t0%<!y#7=f0Q3=!y#~!#D5$Q7LQ7gQ7z!s/$eQ7f!y;~!y;f!$kWF`O2!#Tm07~!#TrKWQ6Xg02\K!y}04\O2S8>O3S8?!#U5I!xz'@!~b,1LQ4`f0O2f!$e7&SQ2ff1!t,&AO!~x8Bf0Q3;!$aO&22!~y~!~y~!~y~!#`]'!~N-!x\I8?Q4@Q!~@+!xAKC!~=1f0!~5&Q1XQ8A!~3$!x77Df0!xq%!x:$O2S8E!xD~!xD$!~>&iQ7yQ7LQ3XQ7h!xXqQ82Q!#:[$Z!$i:'+01T!zd~!zd~!zd~!zd+!#:W%Y!#hC'O!#:9P!#4/RF!zl5Y!zl&f1!#FO$8G!zn7Hf0Q3X!xD~!xD'!zd&kQ7x!zd$EQ7j!zd{I!%`n++01Z!ze~!ze~!ze~1HQ!#BA2G!#BA&!#6^6!#AKLI!#AK7G!#AK'Q!#A>8Jf0Q3E!w|~!w|+!zE&oQ7w!s/$lQ7n!zEz1L!#r_+Q1UO2!#rn2!zU~!zU~!zUc!#v|/!#HuLm!#wf+8K!zMKL!zM/7;!#5f&7mO2S8M!zH7N!x#&S!ws,!x#~!x#/!zX&rQ7v!s/$pQ7q!x;~!x;f6z!#HC06|!w^KO!#S:,0f1O2!#S79P!wT&!$0Q&Q1RO2!$0`2!|U~!|U~!|Uc!$6P/!{xMQ!{x01O2Q!{n9R!w@&N!w4,!w@~!w@/!{n&uQ3!{n%sQ7t!#7HzX!#qP+Q1]O2!#q_2!#7H~!#7H~!#7HaA!yqXS!yq0C!yq<T!#6a+W!yq-!w@~!w@'O4!#oj,!#op,!&_H'2\nS8U!#or%i!#oref!#or1f!#or1f!#orH8VQ5ZO2S8W!#Q7%WQ7bO!%2M&!#g1&8UQ8VQ5bO2S8X!sO&X!sO>cO2S8Y!sO&YQ3d!sO;dO2S8Z!sO&Z!sx>eO2S8[!sO&[!#=K$!sO8fO2S8!$lf%8\!sO>mO2S8]!sO&]!sO'3!'2//O2S8^eQ8^eg02^2S8_Q8V!#qU%3hQ1HO2S8`Q4N!$a3%5!u9$4S8aQ2AQ!s@0b!s@&b!s@4cQ3dO4S8c!s@4d!sZ&d!s@4eQ7mO4S8e!s@4f!s@&f!s@4m!s@&gQ2DQ8`O1S8h!y11S8iO2S8jeQ8jQ1yQ3veQ3veS8kg02_;S8l!{#&j!{#fg!{#2g!{#2g!{#1S8m!{&:Q8hO2S8neQ8nQ7Lg02`DS8!%,8&i!u%&k!u%fh!u%2h!u%2h!u%3p!},<qQ4Ng02aLS8rQ2?g02bRQ!$za$1!%/1-!%1=+8sO3S8tQ2FO4S8uO4S8v!#:h%!{>%4sO2S8wQ!&q]+8sO2Q4]O2S8x!#q55!&|'%S8yO1S8zQ!#q5'8y!s>%{!#9A~!#9AG!#pQ,!$O'E!#Q114rO2!$0W'!#9bJ|!tz&83!v-'lf1!sq%!#Dw7}!#q0-2!#Dbz8zQ!wT~!wTL!#dGJ!wN18s!#pt4<!w_T~!w_';!{H%f1!{F,!w_690!#oh-2!#E%|!#9N'2lQ6bQ8q!$h5$9!yK'!t|%Q9!t}-O2eg02cXS92Q8qQ8tO2eQ2?p-0Q4QQ!~o$Q8uO3S93g02d]S94!#4|'8qQ4I!sJ05O4Q!so%95O2!%62,101eQ8veQ1yO4g02eaS96!so/!#:g$!sr$O2S97Q8uQ2DQ97O1O3S98O4S99eQ99g02fjS9:p,2fxQ1_g02h6S9;Q!%27I!s%>5mO1S9<O1S9=O1!s$IS9>Q2AQ2?Q2F!s/&4EQ2DQ2?!u0%?O3S9@Q2AQ1?Q7\O1Q6eQ7\!$gF$9A!s?6gO2S9B!s?6iO2S9C!s?6nO2S9DQ2D!s?'O1S9E!#<9'9FQ7^Q8iQ98p+03l!#9o_i!#9o1i!#9o1i!#9o19G!#9o+S9HQ5<!#9p$Q1x!%;f%jQ1{g02i@S9IQ5\Q1|O1S9JQ2A!uS$B!&b'%!s4%\Q2;O1S9K!s7&7W!sN,3\O1S9L!s7-]O1S9M!s7-^O1S9N!s7-_O1S9O!s7-bO1S9P!s7'[!t5'X!s82g02jIS9Qg02kQS9Rg02lYS9SQ6\g02maS9Tg02niS9UQ9RQ!s?$Q9Ug0301S9VQ5gQ2CO2Q5\g0319!$2p3!,%E/S9WO1S9X!}z$9Vg031WS9Y!$ml&!xo$!#j&%S9Zg032_S9[Q9UQ9[g033gS9\!tN$TQ9Z!s:%4oS9]Q9\Q4\Q9VQ9ZQ6\!t,$!%9d%2!s%~1!'0u1!s;2!s5=4_O1!s$~!s$+S9!y>$_O!%au&4qO1S9`O1S9aO2S9!#J:%!%,j'9bO2!$X5$9c!wi$Q9c!wW$S9!#K6$9Z!vy&!za$eO2!ye&9d!yn']!zB,5H!{V,BQ5I!s40J!s40K!s4+7Y!s=-M!sK0N!s40O!s40P!s40Q!s40R!s40S!s40T!s40U!s40V!s40W!s40X!s40YO1Q2D!#4a$3!s$GS9f!sC?gQ2Dg0367S9hO1Q9<Q!#K@$!#Ls'!#Lb'!#LQ'!#L@'!#L/'!#Kv'8gQ!#L#12!$W?$2Q7a!y>%i!$?t$!sJ0!&od%!sB8\!s=83!s=:]!s=9^!s=9_!s=9b!s=9c!s=85C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=%!#T72!s$US9j!s71!t9$rQ8tQ2DQ8r!#AN$kQ2D!#Cy%8rO2O1S9l!sF'Q!#D<$!s%%7\!#X'$9mQ3hO2S9nQ7\O2S9oQ4NQ!s4$!s/$mQ3hQ4N!sV%!%K%$O4Q3]O4S9pQ5n!ui%!s\Ex!s\&!%K}$9q!s\Iu!t:+rQ5g!t:Kr!t:+]O4Q2DQ9o!v<%s!vZ&9S9tQ7JQ3jQ4Kg037=S9uQ45!$TR$2S9v!t$$!s9+Q!sU$O4S9wO2Q1GQ9vg038FS9xQ1_Q9;Q9>Q4EQ9@Q9Fg039GS9yQ1x!#DO%!#TD$9HO2Q98O5Q!$Uc&8Q9wO3dQ4Fg03:SS9zQ16f0O1Q16f!&Ju%1GQ16f2O1f1f0!$Xg'4Rf3!&/V$Rf3!%WP$S9!&3p%!sI,!$8V$!s/$0O2!sc&6f3O1!sA$!$[s%S9|Q9{!sB&4O1!t$$!sB&g03;!&++&3f0n20!#KC&12!s-%0i2P2b!$Z3$Pi2Q2b!$Et$Q!s+$JS9}Q!uM49|pB112P!s+$Q!s+$JS9~f0Q1<Q1zQ23Q1xO1S:0!$a^&x!w=%!uM$!sK%!uO$Q1<Q:!uQ$dO4i2R1!#Pr$RS:1f4f3!u/&L!%\?-g03;US:2!#[{%m!#[{ej!s6,O!s62W!s6+!#I2,:!}{/!#[{/:4g03<ZS:5Q9tO1S:6!xb%KQ2>Q1GQ2?Q!,CK$3=^S:7g03>fQ7^g03?nO2S:8Q:6O2O2Q2FO3S:9!$Zo&!%]k&!'Vv5!v1%A1S::!#PG%kQ:4Q9tO4!%_b4!'Xr%3!'Xr3!$Ws$!u5$B5S:;!u5&<O2O1g03C7S:=Q:4!sb$g03D>S:>!sJ&?O!'I-&O!%_B/!%a</!wv+n!wvfk!wv2k!wv2k!wv3@!wv<AQ!wi0!w8440!w88Q!w3+lQ:A!w3:n!w3&l!w3:AQ!v~%Q:=Q:A!ss&!vl9!%e$@!&^s%3!&^s8!s=&O3S:!'S+$!%hH953Q!%g$'lO!%g$%Q!%f{-!'\j%!%>I'!%f{4O!%i'@4!&_Y7S:CO!%i-20!yN240!yNfm!yN2m!yN2m!yN3D!yN<E!yNC2!#7{%:F!yQ<nQ:E!yQ940!x@&n!x%$S:G!yT5E!yT/E!sv&!yT3!va01!vafn!va2n!va2n!va3H!va<IQ:6f1!va60!#;X$S:J!vj&!s5&K!}=>oQ:I!vj:1!vj&o!vj&L!vj+1!vj'I!vj/I!sv&!vj1!}8@4!&cy%4!&cy8!s=&O3S:M!}8J40!}8740!}8d!&d_7S:N!}83S:Of0!yR,3!yRe!uI%!yR,!s6/!uS'!yR1P!yR:Q:6f3!yO86!y@%Q!uc&!s5&R!yO=4!uW'4!uWf1!uW21!uW21!uW3S!|'<T!{3:4!z#&2!{3&U!z&+4!{3'T!{3/!tf$2!{35!vX47!vI%V!vX&!s5&W!vX>3!vX&5!vXf2!vX22!vX22!vX3X!vX<Y!vX:!'bZ%4!u~%S:Z!vX+5!vX'Y!vX/Y!sS%!vX0!~cA!&iY%4!&iY8!s=&O3S:[!~cK4!~c84!~c@S:\!~fG9!xO%]!~i5^!~i5_f0!yF3!sf&`Q!si3!y:06!y:&8!y:f5!y:25!y:25!y:3a!y:<b!y::8!x0&6!y:&c!x3+8!y:'b!y:/b!sS%!y:2!uv-7!uv&9!uvf6!uv26!uv26!uv3d!uv<e!uv:!'iV%4!'i?$S:f!uv+9!uv'e!uv/e!sS%!uv-!|0A!&m#%4!&m#8!s=&O3S:g!|0K8!|088!|0Bh!|0G=!{H%i!|05j!|05kf0!xd,9!xd&;!xdf8!xd28!xd28!xd3l!xd:!xa:<!wY&:!xa&m!w\+<Q!%'c,4<!uBf9!uB29!uB29!uB3n!{$<o!zE/o!u7%!zE0!u^3!'oa%4!'oJ$S:p!u^+=Q23!#v[$:q!sH,O3S:r!%:f+!su$!s[3!v;+=!v;f:!v;2:!v;2:!v;3s!v;<tQ9J!v;+t!uJ%2DQ9!&Dt%!v@:>!v@&<!}S1>Q!v5%!s=%!{s'ef0O1Q:rQ9}Q!#[?'}Q:q!#[7&|!#[72}!#[7+q!#[7%!#[2&u!}1&!,v?%|Q1yg03EAS:v!s7%O2dO3Q:qO3S:wQ52Q1=Q:q!sY$!u<3@!u<&>!xV&x!u?+@f0!s?,O3i2S1b!xM$Sf1Q1}f0O6!su5!&uw%4!&u`$S:y!su+?!#4c%!&uz&g03EdS:z!#5U=!'tm%4!'tV$S:{!#5X3!'tpF!#5U->!#5U7>!#5UA|!#5U$S:}!#5X@C!#5X$~!#5X2!#5U0f@Q7L!|0'!w5-!uI&>!uI/!,~29@O5S;0!u_-0f@Q22O2S;1!%;&,S;2!sJ37O2S;3!v53=!v58=!v5A;4!#8d&S;5!t63:O2S;6Q2<O3S;7!vM10fB!vG$;8!vV&!s5&9!vV1S;!sk$;O2S;<O2S;=O2f0Q7LQ;0Q;=g03F>S;>p!&ZO94@f@Q2Ep+04;f8Q4FO:!sb$2Q;<g03GMS;?Q1=Q;1!#4I/@!#4Ie=!#4I1=!#4I1=!#4I1;!#_V;;Ag03GkS;BQ9gQ!'4j%!xQ,f<Q22O1S;CQ3j!vz$!xj'2S;DO6Q;2!~\&!s?'!~b$GQ1=f0!y?-!~5%Q;DQ20fA!t6$f0O6S;Ei2T1!$8?$T!v\$5Q;;Q!vW%!xW$!&\N$26Q1yQ:v!s2%!#4+$2>eS;FO2S;G!w#&;AQ!u>%;F!u>+g03HoS;Hg03IMS;Ig03IjS;JQ6\Q2fQ2lQ;IQ!s5&lQ1h!vp-!%~p$2CO2S;KO2Q9W!#Ni$hQ;4!sC&3YO2S;!&jn$;Mg03K2S;N!s|$NQ4dQ2fQ;MQ;NQ1hQ4d!sa$MQ6]!$:2%Q9^O!&0r$ZQ9aO2S;OO2S;PO2!sJ%!&$A+!&4b$;QO2Q!sE$!s@&UO2S;RO2S;S!tg&SQ!t\%O2Q;MO2Q1\O!x-$Tf<Q;FO1S;!&-m$=Q;TO2O6!|A&;GQ;TO3!x:+Q;H!v6-!vE=>O1Q!v:2:|!tQ&S;VQ!v&3V!v&1V!v&3!uw%W!uw'!ug%WO2Q!u\%X!u\&X!u\-V!u\-Y!z<1!#41/?!#417?!#Z^G!z}&!vW&Y!#<8%=Q;YQ:}O3e!{<&7O2S;Zf0O6!{7-7Q;:!{7&;6!zg32:!zg+!$8>$;[f<Q2:O1S;\!t>'[O2S;]!wr,6Q;[O3S;^!wu&;[!um0<!t~+!#>I,;[Q2<!&4r&;!#>I1;[!#>I'2<!#>I/!uO&:!}e'_!uO&2>Q2Gf:f1g03KOf1Q2EQ2EQ4Ff0O5O2i2U2Hr!tT$U!s+$0S;`!$ZG-i2V3Hms!st$V!t9%i2W4__rc!s4$W!s\$Vi2X4Hinv!s4$!&;T%n211!wj$1012!ws&!sF$Ri2Y3Hf!tE%Y!sSEZ2H!-4h$Z!sRC!#<E%!sL&0!sL-122000i2[1e!u-$[i2\4Hsok!s4$\i2]3Hfb!s3$]i2^3Hv!s3%^i2_5Hpin!uy%_i2`4Hsc!%]7$`i2a4Hsc!&'H$a!&V@%cO1g03LZS;a!s5$p+03_!%^q^f2Q40O1S;b!&FE%!s3$c!&FE%!s3$d!$L$G!%AZ%!',%$4FQ4GO4S;!v/%!$J{<;f!$f511!$f501!$as$jO!$ODx!&\x-!%^,$!&[v1!&Xg%!%qD-1ZO2!&\Z/!sJ$O!&\n0d!s^$!&\n4e!sv1e!sv'!}?%!&Z<%3MjS;gf1Q55!&`%%g!sN&S;hO2Q1S!#4r,!sF+3dO2S;i!#4u'!ss'NGS;j!sN2!#9H&!-K1';k!#5J0!s4?Q1SO3!~S$NdS;l!t%&f!tq+m!uk$X!s>4n!v$'!s>'O2S;o!u;,!sP'O3S;pQ;h!v]'!sp'h!sp+q!sp0h!sp%r!vc/Q;gQ4E!#Cw$s!vO6j!vO+t!vO1Q!vJ+j!vJ-!v=AS;u!v@8Q!v;+i!t=+v!uI0!s>,wQ1LQ3d!s>,O2S;x!u#,!sP'O3S;yQ;t!v;3k!sp+z!sp0k!sp%{!v;5Q4EO2S;|!v<+f1!v%;m!t'+}!v+G~!v+9!#Q9%SO2S<0g03OFS<1!t0&l!t0'<2g03OhS<!-6S'!sF/3!tb,!sX,4O2S<5Q;}Q2?Q!s^2n!s^&S<6!ux1!um1!uJ5S<7!s738!&;m$<9f1Q<0Q<0n10212S!$1%$21012[1012JpB212S!s+$0n20!sK$!sp&!#9'$1000i2b2b!#8'$!#8\$SQ;vQ!xJ/;zQ!w~82FO2S<:Q1SQ!w1;<0Q<2Q!v3/!uv2!se%!uZ5;!uZ&<!uZh!uT/!sK31!sK7Q;mQ!~Z/;qQ!~652F!~6$<=!ux$!}1;!vjF2F!{j%<>!vja>!vj9?!vj&@!vjt!uTK!y@%A!uT?!$hk4!'e9$2S<BO1S<C!$hk+<B!s>%D!$d=Y;bQ3{Q;cQ60Q;d!&AJ:3PKS<EQ1H!&GB&f1Q6pO4S<F!%}q`!&Aj$!#;8%2S<GQ4@Q6Z!%3H&<H!%-s+!%~x[<G!su+I!su,iO8!$eB$!#AE<!tj$Xf0!#;#$<J!#;#$!{N%KQ6k!#WX'!#W^&!%~Z+:O1fDfG!#AXy!{aBA!{a9L!{a&M!yx8o!yx'NO1S<O!yx-N!s>%P!yx~Q!y^E!xyE!xL-!y+D!&NT-<Q!xyI<JQ<K!#:g&Z!vk&R!xs>=O1fGfJO3S<!#3O$!xvtOQ!w]~!w]~!w]7!$p+$;kO2S<T!wh2U!whU;k!wh&V!wh5Q!wVy!#9A1112[11!#9AA1!#=,[!sK/1!sK;O4O6i2c2S!#hO$c!$Jx$!#LX&b!#LX&!#G:'!#Mb+!#FE,!s;+!#IW-!#NX%5!sJ2O3!s:,d!s^'!#G=1e!sv7!#NC%!$BZ>!+#Q%3!+#Q83!+#QK3!+#QD3!+#QH1Q;n!&5_%!$CY-g!#]g63gO!#]gBQ1!''VAl!ux&j!ux9j!ux:!''D@nf!''DK!&8~&!&'m&h!%/$xV!s6'!%-d-!#j>2<WO3S<XQ!'#p&Q!'#P8nO4S<YQ!&,N2_Q2FQ!&~Z,<Z!sc1z!sc$gO4S<[!sZ/g03PiS<\Q5gQ5\Q1ZO1S<]O4S<^Q!'#C79<O1S<_O4S<`Q!'#;+<aO3S<bO3S<cO3S<dO3S<eO3S<fO3S<g!&<t+h!'#@9<!'#@1!&~}7!,+@%S<hO1S<i!#=l,!#TO$<jQ!&wx'6?Q!&wE36CQ6GQ6OQ<iQ<jQ!&iN6!&3x:iQ!&3x%b!%3:xV!s6'!%2v-!y;4k!%#f$<l!&hu-!&5M8<k!&ha'!{T$!&5M0hQ<W!&h[/<XQ5aQ<f!v9'!&ds6<W!$|S$<m!s4'!&ds9!t+%a!t+0<YQ<e!xv0!&ds,gO1!s0,f;!&ds/gO!&ds3h!&Bl/!u$%!%Htj!&Bl'Op!$8i$!&c%~!uV'!&c%0gO!&c%9g!{L%nQ!&'''!sc'S<oO2Q1KQ!sC4EO2S<p!&Bl$<nQ<o!s+$pQ6I!s/$n!&Bl%<nO!&c%I!wr0!&c%/!#8a$!&Bl/!wbA!&Bld6~Q!&^,,8!%P1$4O!&@9~!&@9Q!#3?&<l!&^,D<k!&@9>!|d$<Y!}j1jQ<d!|d0!&^,,!wp$!s0'f:!&^,/!|d1T!|d~!|d1T!|d~!|d&T!|d4T!|d;T!|d-q!#Dx+!|d,r!|d&!sC3!|d$s!|d&qQ<r!s+$s!|d$qQ<q!|d'qO!&^,I!wr0!&^,/!|d~!|d;79Q!&[P,!|d&3!|d~!|d`x!|dFi!#;PAj!#:J0ZQ<c!{hr1!%B3V!%hwE!#\M'!%iTK!'-g-!&PAC<tQ!#QA$1L!#l'+!%B30S<u!~8/fBO!&[LyL!#?]&iO2Q<m!#5s5Z!x51[Q<b!#5s/!'VI,!}#$!s0'f9!#5s&V!#5s4V!#5s~!#5s/V!#5s~!#5s$V!#5s3V!#5s:V!#5s,v!#RN+!#5s+w!#5s%!sC3EO2S<x!#5s%vQ<w!s+$xQ6I!s/$v!#5s&v!#5sE!wr5!#5s&V!#5s~!#5s=1!%o2n!&lzG6y!#\%'y!&[7P<z!vI$!&[7$Lf0!&|M$<{!&[74<|!z?+!#8>%2!#8>~!#8>^z!#8>Eg!#A|A[!#3/0^Q<a!$+Q$!#3h%gO2!s1&<!%NR$!sg3!#MQ0!#Rk+!#3u/!&h>,!{%$!s0'!'Rf+W!#3u4W!#3u~!#3u/W!#3u~!#3u$W!#3u3W!#3u:!#\D+S<}!~k$!sc0S<~!#3u%!sC3EO2S=0!#3u%}Q<~Q<}Q=0Q6I!s5$}!#3u&}O!&h>I!wr0!&h>/!#Bj~!#Bj:BQ!&ec,!}R&1!}R~!}R`|!}RE<_!}RB`O4eQ!&e^$<X!&e^0O6O6!&cy+!sU$!&dV'<gO3O4S=1eQ=1Q!&eX1iQ<k!&eX'<`!s/'!#]|&!#^T'!#^w+!#_B&<YQ!&eL,=2!s,%3!&eS0iQ<kQ=!tM$4eQ=4Q!&eN1l!&eN$=5!&eN=l!&eN$=6!&eN$=7!sG6kO2S=8!&eN$=9!sG6nO2S=:!&eN2=;!&Y>$=<O2S==O2fIQ7LQ=7Q==!&eY$=9Q=<!&eY$!sS$f@!&eN7=5!$P1-3l!#^Bei!#^B1iO1Q!%WI-!#^B2=>!&e75=!$F/&=>Q!&e/4=8!sD-!&e#3!vM$!sD'!&dw5=?eQ=?eQ7[Q=>!ul%7^O3S=@eQ=@Q7LQ!&`F$!&_}$!&_b$!&_F7jO1O2S=A!#PY+j!&^+&=BO2S=!,[M0!v,%!s[&D!#BA+!s[,EO2S=F!s[1O!s[-GQ!#[Q'!s[,HO2S=I!s[1W!s[-J!#6\+!s[,KO2S=L!y[&MO2S=NO2S=OO2S=PO2S=QO2S=R!&_x@!,hR%S=SO1S=T!#f<+=!$TV$=U!#;%k!&B2'!%kC'!&QRz=TQ!u-o:Q!&YT0!&N<~LQ7gQ=RQ!&YT'!uBr@Q!&Uw26!wK~!wKnCQ8Df0Q!&Rb,6!wL~Q7iQ=QQ!&Rb'!uCr!&Rb7X!wO~!wOnFQ!&OP5X!wR~Q7kQ=PQ!&OP'!wRz!&OP0^!wS~!wSnIQ!&L_6^!wT~Q=CQ=O!s/$AQ=B!wTz1L!#cn+!&L_-!#c}'!wd~!wdmLQ!&I{3!%$Z%!uC~!uC'!wt&FQ=N!s/$DQ=E!wt~!#WL&Q1NO2!#W[2!wt~!wtk!&A3u!#[_/!&A3K=V!&A3-<{!&A3:=W!yq,V!yq-!w@~!w@'!yq&IQ=M!s/$GQ=H!yqsOQ!&Nq0!yq$!&Nq+!#yL'!~g~!~gmQQ!&Lt3!wt&!uC~!uC'!wt&L!&92%=JQ=K!~g{X!#Xa+!$ee-!#Xp'!wt~!wtmSQ!&Jw3!wt&!uC~!uC'!&Jw5!&Jy0Q!&Jt'!%csq!#R#'!%cW-!#U@3X!&J]$=!&Ic%=Y!&I:9=X!&J]$=!&Ic%=Z!sO>cO2S=!&Ic%=[!&J]9=X!&J]$=!&Ic%=\!sx>eO2S=!&Ic%=]!&J49=X!&J]$=^!sO&^!sO>mO2S=_!sO&_!sO=9<O2S=`!sO&`!&K-:O2S=aeQ=aeQ8_Q=XQ!%sp$!%|rj9<!&Is$=b!%tZ5S=!w7$deQ=dQ8kQ!&I]'!%eeqV!s6'!%eI-!yh4e!&IF$=feQ=fQ7LQ!&IA'm!te&o!tefl!te2!s6-O!s62W!s6+!%/++!u6>gQ8uO4S=h!#6_%8wQ8xQ<CQ!$^0[!#4B5|Q!&EO1!#;@z!u-r~Q!&Bv1!#;'|!}>+!$CX$=g!$B6$=iQ4rO2S=jO!&By&=i!&By/Q92Q=g!&Bt/93Q!&Ba'mQ=gQ!&BS&!s1%!&BS3=h!&BS$Q!&BN'!s\%8O4S=keQ=kQ!&B'+!%yW%!&@_1!s/0!&@h'=l!}g%m!z[$!&?w%!&@_09D!s40!&@I/!&@p6<_O2Q!&@G+O3S=nQ7^Q=c!&@I$40!|w`m!|w2mO1Q!%jY-O3S=o!&@/5nQ1{Q9IQ!&?z9!&?r4!&?j'!&?b'!&?Z'!&?R'!&?JEQ9Q!&>z,TQ!&?10Q9VQ5n!&?+$!&>Y$S=pQ9VQ!&>W,!vo$3YO2S=qO2S=rQ!&>U&Q!&>P'!s;&!&>K,=r!&>K&9!wW$aO2S=s!#9K$!$1H&Q=sO!&;9%=t!&;9$=t!t9&u!sQ$=rO2Q!&;1,=uQ!&7c?=v!%Ir&Q9=Q!#9jg=bQ!&-J2O3S=wQ9kQ!&-+0!&'q-9pQ<_!&+0Jz!&+0'!&+c+!&,J49r!&-?$!&+F'3S=xO9S=yQ=3Q3jQ!&+63!s@$O4S=zO!&+6%Q!&+11=mQ=nQ!&++'=c!#j_%=o!&++4=z!&++$Q!&$=<!%q5{V!s6'!%pq-!#:I3{Q:5Q=yO1S=|!&#q7Q:7Q:8Q=|!ys$2FO3S=}!#t~&HQ!%q'A={Q=y!%VU'!%pi,!%tU&={Q:;!tO&~O!%QJ%={!sd%:>!s@%>!tg$!%hl'O!&#%@42!vgfo!vg2o!#>[1o!#>[1o!#>[J>1Q!w00!vk/!%J<$4f!&#8?40Q>1!vt/!%PO,2!%PO%0!$_Q2!w3%>1Q!w',>1!ss&!v{9Q:Of!%|S3!%okqV!s6'!%oO-O3S>2!vR23!vR=:RO3S>4!vL<2Q>3!zB0U!v553!v5/3!s\&!v53!v#0!%o:qV!s6'!%nv-!yP45Q=|!%{W,!u|+:JQ!%q?A>5!uy0!%oA+!%Or&>5!uy/5!s\&!uy1Q:_!%x@-7!uyf4!uy24!|t1!s6/W!s6+!|tH6Q=|!%xR,!vJ,!%xI&!'X\$>7O!%n[~!%n[7V!s6'!%n?-O3S>8!u:29!w{0!%n&+!%wp&>9!w{/9!u%%!w{3!uv3!%wg&;!uv%:!uv>!%n[yV!s6'!%n?-!x/4;!us0!%n#+!$-Y&>;!us/;!t~%!us0Q:k!%tE$!us,`Q!%ku2!ug0:!%iBxV!s6'!%h~-!ug4<!ug0!%k,+!$/<&><!ug/<!t~%!ug1!uB/;!%hIxV!s6'!%h,-!uB4=!uB0!%j4+!%s+&>=!uB/=!t~%!uB-!$sW5!%e0,0!%e01S>!sN%!%d>E<O!%S|6<O!$u;>S>?O!%rmEA!|_%@O!%rm2>AO!$w%2!%rj,=!wn&?!wnf<!wn2<!#6M1<!#6M1<!#6MKB!x?0!%fC+!%rb0!%b&qV!s6';!#[s=>C!ya/Cp+04>!ya1!u&%!%jj+=!%no%!%jj&S>D!%q~2!sS/!uW/A!uWf>!uW2>!wk2>!wk2>!wkLE!%r5,>E!uY%!%r5DB!#Db%@!#Db0!%r5&!s=%O!%r5/>DQ:uQ!%pxB!/]2%4!/\s$S>F!t&+!%px%!/]4&!wB$!%ps>C!sp&A!sp&!&@<+!%ps&A!uU'!%pn?!-dM%4!-d6$S>H!#3Y3!-dPF!#3V-B!#3V7B!#3VAI!#3V$S>J!#3Y@!-e9E!%pk-!w$/!uF&!/a7-!%pO$!%p1-!%p#4A!uF8A!uFBK!#5v&S>L!t2$!%og0!%o^'!/ax5S>MO2S>NO2S>OO2S>P!%o[,>PQ!%oV=D!%oV'?!%oV0>OQ!%oQ7D!}tfA!}t2A!}t2A!}t2A!}tLQQ;BQ=v!%o[4Q;CQ!%oC&;!#d%$TQ7LQ>LQ>N!u`'!%n2&!sm+!%n2,!%j\JA!%j\4>K!%j\&>R!%j\2!s8%!%j\'>R!%j\7>S!%j\/!s5$;RO2S>T!t1&T!%j\+>RO!%j\'>UQ!%m3'>U!%m30>UO!%m3TB!uU6I!uU+!%m33>!%m30>!%m38>!%m30>!%m3'>!%m3%>!%m3,>!%m3,>!%m3>C!}=8CO!%6JBO!%m32>!%m3+>YQ>JO3eQ!%m%5>M!%m%2!zM,!%m%&;[Q;\Q;]O6Q;^Q!%kA'!%jg0!s;$!%j`%!s+$!%jX%!s+$X!%iOGY!sLH!%jCc!tl$[!s+$\!s+$]!s+$!%2J$!uS%`!s+$!%ig&gO1Q!%ib$gp+03!$s?`!%E_4!%hN35!$%g05!%hN$!+&vz!%hN-!$^=$!%gV1!%=_%!${e-!%hN3!sJ$O!%hN0h!s^$!%hN4i!sv1iO!%hN4Q!%hI0k!sI&S>!sN$!%dx3!%bW&!%ar:!%bw'>[!%arD!%Zj9!%Da&j!tZ+\!%Cl/!s>'!ua'!s;'!%Dd-!sJ'O3S>]Q>Z!%DX2l!t&+^!sm0lO1O2S>_!vA1!%gz6n!u`+`!v';!sI'!%dtE>a!v'B!%ek'>b!u?0!s>'Q!%g,-m!v'1!sJ'O3S>cQ>`!v'3o!t&+d!sm0o!v'%e!v'1!%giE41!sx+f!usGg!us9<0Q!%gY&40!sx+h!%ft1!sA'!%gT+!sS+O2S>iQ>fQ!%gQ342!s[&S>jQ!%fbi!sE$!%`B&>bQ!w2/>dQ!vf2!%ej$!uq>>hQ!u3/>jQ!%e~~!%e~?>\Q!|T/>^Q!|02!%et$!{';!v&E>!v&U@!wz~!wz<A!tv?!$`534!-F:$2S>kO1S>l!$%_&mQ>!%q_$>m!#:yk1!%YZ5E!u&$!s+$6pf!,,U'O4!s2/S>n!%/a`!+d3$!%eF$7O2S>o!$|Q&>p!%e;_>o!%f20>q!%e;S7=!'rN$!#89$r!%e1;!~q$>O1fA!%e1{!{%6!%d^743!yK'sO1S>t!yK-!/qR$>u!yK~Q!x|E!xDE!wo-!%d1J7=Q>rQ!%c{:V!#MP%fDfJO3S>v!se$!whttQ!vz~!vzvU!vzP!%c56!vhy!%c5~!%c5_d2L!#Zq$df0O1Q;o!#B>+g!#A~&!#AO-g!#B;6!#Hs$;iO!%bo,h!sO'!%wH%wQ;x!$%n0!&}L?!#Lk$!-]D&!&|851!#F|0!tw%!%aT%g03Q[S>wQ4\!$%n%k!#R86!&+J$!#R8<!s;$!%a\6!&zV/!%aE$n!#`P9!%aE1!&{}0O!#_<1O!%a19lQ=eO3S>x!%_g5!%_V4!%#L'!%_4-4EQ!%_/$<]O4S>yQ!%_N0RdS>z!%_N%3dO1S>{O4S>|Q<aO3S>}O3S>~O3S?0O3S?1O3S?2O3S?3O3S?4!%3]+l!%_#9@!%_#F!/`u%S?5O1S?6!#85+?5!s>%7!%_#I?6Q?7!%_#OmQ23Q=!y_$!%,4;=g!%]J>lQ=e!%]J/>xQ5aQ?3!t\'!%]J6=e!%]J$?8!s4'!%]J9!t+%a!t+0<YQ?2!wA0!%]J,kO1!s0,f?!%]J/kO!%]J3l!%7x/!u$%!$Gaj!%]J09!%]J~!%]J$kO!%]J2kO!%]J9!#EK$?9Q!%$Z'!sc'S?:O2Q1KQ!sC4EO2S?;!%7x$?9Q?:!s+$;Q6I!s/$9!%7x%?9!%]JJ!wr0!%]J/!#4O$!%7x/!wbA!%]Jr<!$[i$8!%7x~!%7xR!}b$!$Lk$!%]JC=g!%]J>!|d$!%]J->xQ5jQ?1!|d0!%]J,!wp$!s0'f>!%]J/!|d1T!|d~!|d1T!|d~!|d&T!|d4T!|d;T!|d-<!#_N+!|d,=!|d&!sC3!|d$>!|d&<Q?=!s+$>!|d$<Q?<!|d'<!%]JJ!wr0!%]J/!|d~!|d;!%]J0!|d&7!|d~!|d`x!|dFi!#;PAj!#:J0ZQ?0!{hr<tQ!%Zz,9O1fFO!%Zz~=e!%Zz$?8!#3K5Z!ue1[Q>~!#3K/!%Zz,!zW$!s0'f=!%Zz/!#3K0V!#3K~!#3K/V!#3K~!#3K$V!#3K3V!#3K:V!#3K,?!#I^+!#3K+@!#3K%!sC3EO2S?A!#3K%?Q?@!s+$AQ6I!s/$?!#3K&?!%ZzJ!wr0!%Zz/!#3K~!#3K9<zQ!%XW,!#3K%6!#3K~!#3K^z!#3KEg!#=1A[!|d0>yQ>}f4!}E,<]!%XW$=e!'{M$?B!sj5>y!sj1|!%YC'?B!sb&>{O2!s_6|!~11!%Y;5l!%Y;/!yB$!s0'!&+a+!sB,!%Y;0!~6~!~6,W!~6~!~6&Wp!~63!s8-!%Y;5!~6&C!}+$!sc0S?D!~6&!sC3!~6$E!~6&CQ?D!s+$E!~6$CQ?C!~6'C!%Y;J!wr0!%Y;/!#>[~!#>[:!%Y;/!~6&5!~6~!~6`|!~6E!%Y;=!~6%!%Y;,>x!%Y;4!%Y=-!sW$!%Y='?4O3O4S?FeQ?F!%Y=2mQ=g!%Y=4>|!s/'yQ=2O3S?GO3O3S?H!%Xt0mQ=gQ?HO4S?IeQ?IQ!%Xt040!%Xt$?J!%Xt<40!%Xt$?K!%Xt$?L!sG6kO2S?M!%Xt$?N!sG6nO2S?O!%Xt2?P!%R?$?QO2S?RO2fMQ7LQ?LQ?R!%Y#$?NQ?Q!%Y#$!sS$fD!%Xt7!u7$!$9T+!'\/&=o!$8#0?S!%Wp5?K!sb&?S!%Wp5?M!sD-!%Wp3!uI$!sD'!%Wp5?TeQ?TeQ7[Q?S!th%7^O3S?UeQ?UQ!%WpLn!#3g$V!#K#+n!%V%&?WO2S?X!s[1V!s[-Y!#?7+!s[,ZO2S?[!s[1O!s[-\Q!#Uw'!s[,]O2S?^!s[1W!s[-_!#59+!s[,`O2S?a!xW&bO2S?cO2S?dO2S?eO2S?fO2S?g!%Wp@n!#_,&hO1S?!&?-,?!&?-$?!%ksl!%Wp4!%SKz?iQ!u-o!%Wp3!%SJ~Q7gQ?gQ!%Wp'!uBr!%Wp4:!wK~!wKn!%Wp4:!wL~Q7iQ?fQ!%Wp'!uCr!%Wp7\!wO~!wOn!%Wp7\!wR~Q7kQ?eQ!%Wp'!wRz!%Wp0b!wS~!wSn!%Wp8b!wT~Q?XQ?d!s/$VQ?W!wTz1L!#^<+!%Wp-!#^K'!wd~!wdm!%Wp5!$e]%!uC~!uC'!wt&[Q?c!s/$YQ?Z!wt~!#Ve&!%Wp-!#Vt'!wt~!wtl=VQ!%Us3!wt&!uC~!uC'!wt&^Q?b!s/$\Q?]!wts!%Us2!wt$!%Us+!#qu'!|j~!|jm!%Us5!wt&!uC~!uC'!wt&a!%F:%?_Q?`!|j{X!#UA+!$S2-!#UP'!wt~!wtm!%Us5!wt&!uC~!uC'!%UsG={!%TQ$?kO2Q1XQ?k!%S-:{!%TQ$?l!sO&l!sO>cO2S?m!sO&mQ!%TQ9{!%TQ$?n!sO&n!sx>eO2S?o!sO&o!%SW:{!%TQ$?p!sO&p!sO>mO2S?q!sO&q!sO=9<O2S?r!sO&r!%TQ=?seQ?s!%TQ${Q=!u{$teQ?t!%S=%>1!%Qs$?ueQ?uQ!%Qs,41!#Vh%!+%bqV!s6'!+%F-!$hm2?v!%QJ$?w!%QJ/>lQ!$JG[!{q6!%QJ3!#6oz!u-r!%QJ3!#6Z|!z7+!%QJ$?v!%QJ$?x!%QJ$?!10U&lQ?x!%QJ3?v!%QJ:41Q?v!%QJ'!s1%!%QJ3?w!%QJ1!s\&8O4S?zeQ?z!%QJL4EQ=lO3S?{!#a{$|Q!%PB14Q>2!%O;442!%O;~!%O;TRQ5\Q4\O1Q=pO2Q=qO2S?}!%Nm5!s;&!%Nm,?}!%Nm4?~!#3g$!%Nm'?~O!%Nm%@0!%Nm$@!,R]$S@1!sQ$?}!%Nm0@1!%Nm@@2!%Nm-!%Mj3=xO9S@3Q?H!%LM7!s@$O4S@4O!%LM9!x7%!%LM4>2!%LM4@4!%LMG>5Q:5Q@3O1S@5!%K'>@!0+>$2FO3S@!$s5&2H!%@lE@3!%@l6!%Cg'5Q:;!tO&7O!%@t1:>!s@&8O!%K'N6!#7ke3!#7k13!$z'13!$z'13!$z'J@9Q!w00!vk/!#j}$8!%K'A4Q@9!vt/!%&d,6!~$&4!%,G0!w3'@9Q!w',@9!ss&!v{9!vy1!+4eB!$KN,44O1Q:\O3!$LF&!+3[3f!%L',>!v,>!%D0A>!u|0!%Bc,!yr+!ue/!%Bc&!ue4!tW';Q@5!%I9,!tW+:JQ!%BiA>;!tW0!%AG+!%I9';!tW/!%AG%!tW2!w61g!w6N8O1Q:h!w6,j!w66!|&+!+-VqV!tO+l!{Y<Q@5!%Ie,!vv,!%Ie&>f1O2S@!w&?:Q><!w&0!%Bb+!%H@'<!w&/!%Bb%!w&4!tQ2!%H@&?!tQ%;!tQ>;Q>=!tQ0!%Aq+!%Fv'=!tQ/!%Aq%!tQ0!xS0!%AQC!xS/<O1Q>?!xS+!%@G7!uQ0`Q!%@~2!uE0>Q>C!uE0!%>w+!%FT'C!uE/!%=U%!uE2!sx-?Q>E!sx0!%=@+!%E2'E!sx/!%;M%!sx-!$W,5>!$W,3!%9G'S@<!v_N@!%'~7@O!$Xl>S@=!w8+!%8Z=!'ay$@>O!%E52@?!}A7!vO'A!}I&C!}If@!}I2@!#:M1@!#:M1@!#:MI!x?/!%:b,!%E2&>Q!x?/Qp+04B!x?1!s`%!%=d+!%Ch&!%=d&S@@!%Ch1!sS0!#~D-E!vFfB!vF2B!vF2B!vF2B!#=mKA!%Ch,@A!uY%!%ChDF!#=G%D!#=G0!%Ch&!s=%O!%Ch/@@!%ChF!1tL%4!1t5$S@B!t&+!%Ch%!1tN&!wB$!%Ch>G!sp&E!sp&C!sp+!%Ch&E!uU'!%Ch?!1##%4!0~h$S@D!~74!1#&F!~42F!~48F!~4BE!~4%S@F!~7AK!%CkP!w'/!uI&!1xT-!%Ck=!uI/E!uI8E!uIBG!#4W&S@HQ!%Cn=!1y@5S@IO2S@JO2S@KO2S@L!%Cn,@L!%Cn>H!%Cn'C!%Cn0@K!%Cn8H!}zfE!}z2E!}z2E!}z2E!}zLMQ;BQ@2!%CnL@HQ@J!%Cn2!sm+!%CnDIQ4\!%AE5E!%AE0O2Q1hQ@G!%AG&@N!%AG2!s8%!%AG'@N!%AG7@O!%AG/!s5$;RO2S@P!t1&P!%AG+@NO!%AG'@Q!%Cv+@Q!%Cv0@Q!%CvD!u]:F!u]8E!u]+!%FU3@!%FU0@!%FU8@!%FU0@!%FU'@!%FU%@!%FU,@!%FU,@UQ!%C~3!}P/G!}P8GO!$poBO!%D%2@UO!%D%&@UQ@F!%D%9@I!%D%2!z`,!%D%~!%D%~!%D%rkO1g03SVS@!$Qh$Q4\p+03g!$K3_!%D1E9!#o}09!#m`$!&R[z!%D1-!$Jz$@W!%C<2!$x7%!$bO-!%D43!sJ$O3S@X!s=0!%@M$@YQ!%D:4m!sA%Z!t#,m!t#&S@[!$rF+!%=_%!%DC/o!sO+\O!%DC6!%>~&!%A>:!sF,!%D@PS@]Q1SO3O1!%A@-n!t\+^!$~'/!s>'!ul'!s;'!%A@-!sJ'O3S@_Q@\Q!%A@040!t&+`!sm/!+qi$S@a!vF4!%DH5!%?A&2S@b!%AV:2!v0LS@c!s73d!v35!%BO+@e!uG0!s>'Q!%%8,41!v30!sJ+O3S@fQ@b!v333!t&+g!sm0!'vX$@h!v34!%DPF5!s{+i!u{Gj!s73k!u{,!%6A4!0Uu$2S@lO1S@m!#l{&mQ@!|/&n!#3Vj!&\n9!'oEEI!'oEC!'og+7~!%2HD!s+$OS@o!ta&7=Q>rf3!%2S4!s+$OS@pf0!x$,1S!vn&S@q!#Mx+fDfO!#9k%!#5_qS@r!%IR+4!xz+s!%Hu2!sA&!%IR,!sS'O2S@tQ@iQ!%IR46!s[&S@uQ2QQ<9O1S@v!y@87!y@'wO1S@!/cL,@!/cL$@y!#9pk@oQ!w:$!w#+EO1fGfR!w#{zQ@z!%70kQ@eQ!~{/@gQ!~W5!%LA$!}b5{!}b,@rQ@sQ!x#/!wj&<O1S@|f1Q!u-q!uSJ^Q!#8]-@`Q!#894!%LQ$!#744}!uS-!vBG>!vB9~!sm-mQ!#4O~!%?qJq!%?qCp!#4OVA0!ta&<JQ<K!#4O=A1!|;&V!#4<&AfK!|;y!zR:@O1SA2f1Q@xQ!~gnA0Q!uR1EO1fDfN!~gzA3QA3!~g~!~g7A!{K8A4!{Kz!{E4!/pE2!/X%$!zZ7Q!/W]uA!t0%!ym;MO1SA6!ymt!uzD!/[n8<QO6!v;<<RQ!/Z~&!vDu!/cy$>!u}~!u}OU!u}?V!u}~!sq%!%MK~!%MKZQ@WQ@XQ!#P]'@ZQ@[!#BH&hQ@]!/|h$4\O3f1!#<38!sS,d!sS1!#3L6!sS,k!sS1!#32o!#H}~!#H}$!%]l>g03TfSA9Q1HQ6WQ8>O3SA:Q6:Q8>!%^#&A;!#<<DSA<Q!%U2'!vW+!0%C%SA=!vZ$SA>!#<M4SA?f0!#IZ1!#X;wSA@!#5X5!tz+<8!tz&A!xV+!#<Up<Q!u`-!#H;&!u`zBQAB!}xS1!#<RP!|+,{!|+0!w+B;!w+&C!sV+!tzp!uGJ!~zA}!~zO~!~z~!~z6!#GPq!~:ID!#GG'Q!}y9Ef0!#G?1!#c6x!yp??!yp&F!}vzDQ!u]-!#GJ&!}vzGQAG!}v~!}v0A4!{$0!%1F$!s8$!w4?L!w4&H!w4y!{`X!+MM@?Q6XQ!%rl+AI!%rle!-u-'SAJ!#<^GQ!#<Y%Z!#<Y%K!#<Y/!+YaILQ3df0O2SALQ8G!#<],!0?3%AM!w[$!}_5!z}0AfJO3SAN!t,$!}_t!x|~!x|J!xOE!wzQ<T!wz&O!wzV!wp2;!#E$$SAP!wp:Q!w^y!#3ZV0!#<V[!%oqH6O6i2e2L6!vL$!$3R$!%oG-!&5a$<!%J&/dO2!#e<1!s>'3Q>[O2Q<4Q!+p^4!&3?%!$=e0!,d,@29p!&%o'3Q!,bq4f1Q<6!+R8+>wQ1JQ4bO1SAQ!#}t$!&rE$!#}t2!&4;$!$0F<ARO!s>$!%oh7U!$4P32!$4P9!%oh1!&oZ0O!$391!s-&3SAS!%ok140Q>1O3SAT!%okY!%oZ-4EQ!%oU$>{O4SAU!s@05`!s@,V!%og$AWO3SAXO3SAYO3SAZO3SA[O3SA\O3SA]O3SA^!%J6'40!%ol9D!%ol4!+aM$!+O>I!sR%!%o=L41Q23Q?yO!%C6>?v!%o==!&w\$5^O4eSA_!wY&ATQ5aQA]!t_'!%o@6>1!%o@$A`!s4'!%o@8!t/&a!t/$a!t/,<YQA\!vp0!%oC,oO1!s0,fC!%oC/oO!%oC240!+$=0!+e_]!$eZ4!%oC0=!%oC~!%oC$oO!%oC2oO!%oC9!&?S$AbQ!%@,'!sc'SAcO2Q1KQ!sC4EO2SAd!%N$$AbQAc!s+$dQ6I!s/$b!%N$%Ab!%oCJ!wr0!%oC/!#4,$!+$=0!wb@!%oCr@!$-W$<!%N$~!%N$Q!}h%!$jd$!%oCC?v!%oC=!|g%<Y!|g$e!}p-jQA[!|g0!%oF,!ws$!s0'fB!%oF/!|g1T!|g~!|g1T!|g~!|g&T!|g4T!|g;T!|g-f!$2W+!|g,g!|g&!sC3!|g$h!|g&fQAg!s+$h!|g$fQAf!|g'f!%oFJ!wr0!%oF/!|g~!|g;!%oF0!|g&;!|g~!|g`x!|gFi!#;YAj!|g$i!#:P,ZQAZ!{kr!%oI0=O1fJO!%oI~>1!%oI$A`!#3Q5Z!uh$j!uh-[QAY!#3Q/!%oL,!z]$!s0'fA!%oL/!#3Q0V!#3Q~!#3Q/V!#3Q~!#3Q$V!#3Q3V!#3Q:V!#3Q,k!$<c+!#3Q+l!#3Q%!sC3EO2SAm!#3Q%kQAl!s+$mQ6I!s/$k!#3Q&k!%oLJ!wr0!%oL/!#3Q~!#3Q9!%oL0!#3Q%:!#3Q~!#3Q^z!#3QEg!#=:A[!|g$n!|g,>yQAXf8!}K,!%oO&>1!%oO$Ao!sm5>y!sm$p!sm,AUQAW!%p>'>1Q>{O2SAqQ!se7AU!se$r!se-V!%p9%!uI$AoQAqO3SAs!s`4V!%p7+AT!%p7640!%p7/!z,$!s0'!&=q+W!~y5W!~y~!~y1W!~y~!~y&W!~y4W!~y;!#TM+SAtQ!$Mo&!~y-u!~y&!sC3!~y$v!~y&tQAu!s+$v!~y$tQAt!~y't!%p7J!wr0!%p7/!#?L~!#?L:!%p7/!~y&9!~y~!~y`|!~yE!%p7<!~y&!%p7,ATO2O6SAw!%p<=!s\%!%p<'A^O3O4SAxeQAx!%p<141Q?vO3SA!#Xe&!%p?'AV!s/'UQ?GO3SAzO3O3SA{!%p?/!%6C$A{O4SA|eQA|Q!%p?14!%p?$A}!%p?=4!%p?$A~!%p?$B0!sG6kO2SB1!%p?$B2!sG6nO2SB3!%p?2B4!%jf$B5O2SB6O2fQQ7LQB0QB6!%pJ$B2QB5!%pJ$!sS$fH!%p?7!u7$Q6bQ>3!%oy5A~!sD,!%oy4B1!sD-!%oy3!u'$!sD'!%oy5B7eQB7eQ7[!'N^%4!%oy$B8eSB9QB8Q!%o|K42O1O2SB:!#K]'42!%n5&B;O2SB!3$I/!#<l%!s[&=!#?g'!s[->O2SB?!s[1O!s[-@Q!#VX&!s[-AO2SB!3#;0!~'%!s[&!%~7+!s[-DO2SBE!x<&FO2SBGO2SBHO2SBIO2SBJO2SBK!%o|?!t/$!t1$LO1SBM!$K]+BL!s>%N!#9Kk!%o|4!%kWzBMQ!u-o!%o|3!%kV~Q7gQBKQ!%o|'!uBr!%o|4>!wK~!wKn!%o|4>!wL~Q7iQBJQ!%o|'!uCr!%o|7`!wO~!wOn!%o|7`!wR~Q7kQBIQ!%o|'!wRz!%o|0f!wS~!wSn!%o|8f!wT~QB<QBH!s/$:QB;!wTz1L!#^r+!%o|-!#_%'!wd~!wdm!%o|5!%8L%!uC~!uC'!wt&?QBG!s/$=QB>!wt~!#W=&!%o|-!#WL'!wt~!wtl!%o|6!wt&!uC~!uC'!wt&BQBF!s/$@QBA!wts!%o|2!wt$!%o|+!#rV'!|j~!|jm!%o|5!wt&!uC~!uC'!wt&E!%dl%BCQBD!|j{X!#U-+!$~}-!#U='!wt~!wtm!%o|5!wt&!uC~!uC'!%o|G>5!%o|$BOO2Q1XQBO!%nY9>5!%o|$BP!sO&P!sO>cO2SBQ!sO&QQ!%o|8>5!%o|$BR!sO&R!sx>eO2SB!2-m%BS!%o&9>5!%o|$BT!sO&T!sO>mO2SBU!sO&U!sO=9<O2SBV!sO&V!%o|=BWeQBWeQ8_Q>5!%o|$BXeSBYQBX!%p#%@9!%p#$BZeSB[QBZQ!%p&-5Q>6!%n`$B\!%n`/!$NC^!zU6!%n`3!#5Sz!u-r!%n`3!#5>|!xs+!%n`$>6!%n`$B]!/\|0B]!%n]3>6!%n];!xN$!%n]&!s1%!%n]3B\!%n]2!s\%8O4SB^eSB_QB^!%n`O!s/+9?!%Bl&SB`!%nh28Q>8!%nh56!%nh~!%nhYAQ!%nh/Ba!%nh5!s;&!%nh,Ba!%nh4B!/Rj2B!/Rj'B!/Rj%B!/Rj%B!#4r$Ba!%nh0Bd!%nh@BeQ!%nhCBfQA{!%nh7!s@$O4SBgO!%nh9!x7%!%nh58!%nh%SBhQ!%nk+Bg!%nkH;Q:5QBfO1SBi!%nk>Bi!v4$2FO3SBj!#ea&HQ>:O3SBk!$B{-Q!%fI3Bf!%fI6!%gz';Q:;!tR&l!%XH'!%fQ%:>!s@&mO!%nnN:!%M'e7!%M'17!%M'17!%M'17!%M'JBnQ!w30!vn/!#iT$<!%Pa$SBo!vw<8QBn!vw/!%Um,:!~1&8!%Um$Bp!w94BnQ!w1,Bn!sv&!w%9!%jdS!$J]&!%jdG!zH,<!v3=@!y{$q!v&<:!sd$f!%iB6!y{+<!uh-!%iB&!uh4!tZ'=QBi!%nw,!tZ+:JQ@;O3SBr!tZ<;!sd$f!%iK6!#m''=!tZ/!%iK%!tZ2!%iMS!w<+!%iMF:2Q>BQBi!%m[,!uZ,QQ;9O3SBs!uZ<>Q>C!uZ0!%i`+!%mR'C!uZ/!%i`%!uZ4!tH2VQ:~O3SBt!tH<?Q>E!tH0!%j0+!%mI'E!tH/!%j0%!tH0!vz0!%ihF!vz+@O1Q!%i7,!%h[7!uH0`Q@>O3SBu!uH<BQ>Q!uH/!%g9,!%mL'Q!uH/!%g9%!uH2!sx-CQ@A!sx0!%f|+!%mL&@A!sx-!%e1&!sx-!$Ti5!%c',0!%c'1SBv!vbND!%UI7DO!$VS?BwO!%mLEI!%b;6SBx!{h7!vL'E!#9$%G!#9$eD!#9$1D!#9$1D!#9$1D!#9$Ky!x?/!%dC,!%mL&@M!x?/Mp+04F!x?1!s`%!%gH+!%mL&!%gH&SBz!%mL1!sS0!%bP-I!vIfF!vI2F!vI2F!vI2F!vIL{!%mL,B{!uY%!%mLDJ!#;z%H!sH$!uo+!%mL&!s=%O!%mL-SB|QBz!%mOF!4\p%4!4\Y$SB}!t,+!%mO%!4\r&!wE$!%mO+SB~!ss5K!ss&I!tw1!%mO&I!x='C0!%mR@!3kC%4!3kC8!s=&O3SC1!~:NJ!~:8J!~:AC2!~:%SC3!~=A!3l27SC4!~=1!%mU-!w1/!uO&!w2'SC5Q!%mXC!uO+I!uO8I!uOB6!#4c&SC7Q!%mX=!4am5SC8O2SC9O2SC:O2SC;!%mX,C;!%mX>L!%mX'G!%mX%SC<!s`$2QC:!%m[8L!~1fI!~12I!~12I!~12I!~1KC=Q;BQBe!%m[LC7QC9!%m[2!sm+!%m[FAQ!%j|5I!%j|0SC>O2Q1hQC6Q;LO2SC?O2SC@!%k&2!s8%!%k&'C@!%k&7CA!%k&/!s5$;RO2SCB!t4&B!%k&+C@O!%k&'CC!%ma+CC!%ma0CC!%maF!uc8J!uc3D!tU&2!uc&EO2SCF!uc4F!uc1F!uc9G!uc1G!uc+H!t4&H!uc-F!uc-IQ!%mg6!}_+K!}_8K!}_BJO!%mj6CIO!%mj&CIQC3!%mj9C8!%mj2!zo,!%mj~!%mj~!%mjroO1Q!%me$oQAQp+03k!-QQq!%me3=!#mf0=!#kI$!&f3ySCK!%mh/!$HS$CL!%lj2!$v:%!$`q-!%mh3!4@4$3SCM!s=/!%ip%CNQ!%mh3!%gm$SCO!$=;+1!t#&SCP!%mh?43!sO+QO!%mh5!%hA'!%gd:!sF,!%mhQCR!%j[52!t\+S!%io/!s>'!ul'!$?L+!%l[0!%mh%CTQCQQ!%j[14!t&+U!sm04!v[%V!%mhG!%cW%2SCW!v0;6!v0LSCX!s73Y!v36!%kg'CZ!uG0!s>'Q!%ly-5!v31!sJ'O3SC[QCW!v337!t&+\!sm07!v3%]!%mhW9!s{+^!u{G_!s73`!%mh>!3>{$2SCaO1SCb!#l'&mQCa!s>%c!#3Yk!%gN3FO1fDfS!%[eyCd!%kO+8!va+e!%jr2!sA&!%kO,!sS'O2SCfQC^Q!%kO4:!s[&SCgQ!%kG9;!vw'hO1SC!'7f,C!'7f$Cj!vw}IO1fGfV!vw{kQCk!%_^lCZQ!|Z/C\Q!|65!%kG$!{A5l!{A,CdQCeQ!ww/CgQ@|f1Q!t~q!uKJSQ!#64-CUQ!#5h4!%k?$!#4c4m!uK-!v:G>!v:9n!sm-bQ!}~n!%fe3FO1fA!%vOz!xD6A2f1QCiQ!|Qn!uJ4IO1fD!%tr{CoQCo!|Q~!|Q7A!y=9p!y=3!%fc'!w?66!w?+!%ck'!s5&!v@%!%`{~!%`{ZSCqQCLQCMQ!#Cs'COQCP!#7w&hQCR!%Az$CrQAQO3f1!}u9!sV,Y!sV&s!sV+!wG7!sV,`!sV&t!sV+!}Gp1!%a/~!%a/CQ!%`t$!-sS$AQO2SCu!%L:&Cv!%UkECwQ!%a#1A=!vG$SCx!%FN4SCyf0!#?#13SCz!sy$!}^t{!{l6!tr&A!x;+!#48oCwQ!uX-!#=`&3SC|!uXy}QC}!%Uwl!{oBl!{o&~!vZ+!w#>C!sK+!trp!u?J!~`Am!u?%D0!~`Jn!sV&1!~`~!~`1!%`mq!~$HD2Q!%`m'!}r8D3f0!#>s13SD!#>v~!#>v-!yn&F!}oyD2Q!uU-!#>~&3SD5!uUwSD6QD6!}o~!}o1!3@>%D7!z~~!z~S!%Yk,!%ZWD!%_1F9!%Z5$D8Q6:Q!#:c'!/9lM3dO2SD9!#UQ$f1O2SD:!vc,!#U5&!vh%;!vh$!|25!|/0>fKO3SD!3QI$!|/~!|/1H!xS'!%#O$AQO2!|:`!xLX!2`LV>oQ6:!%dy,D=O6SD>!y=CD=!y_lO!yQ4!ySHGQ1H!yV%3SD?!&&r'!s?&!#Vj%D@!yo&2O2SDA!wt'P!y_7!ye9;fGfKO4SD!y=%8i2f8!2yn%!%0?$fi2g!s8'!%'V$gi2h!s8'!#fi$hi2i!s8'!#7`$ii2j!s8'!uX%ji2k!s8'!ud%ki2l!s8'!#JY$li2m!s8'!{A%m!z]/!#5110!#>-~!%b?On2E!%b?$nf0O1Q2QQ<6O1!%`H212Q9!59i$DC!#pZ$3oO1Q!%_t%!%^V'!%^Fd!%^5-2F!%^5-DD!%^5$DEO3SDFO3SDGO3SDHO3SDIO3SDJO3SDKO3SDLQ!%[^1DKQ!%Zg1DJQ!%Q81DIQ!%Ga1DHQ!%E11DGQ!%;Z1DFQ!%:}1DEQ!%:P-!u-$!&NB$As!%\T4DDO4eQ!%0ONDLO3O4SDMeQDM!%0O%!%0?4DDQ!%01%DN!%015DNO4SDOeQDOQ!%'|$!$V^$!$VL$!$P+T!'?a$O3SDP!$Oy~!$Oy~5\QDC!$Oy/DQ!$Oy5!s;&!$Oy,DQ!$Oy4D!74X%!$Oy'DRO!$Oy%DS!$Oy$DS!$Oy$DT!sQ$DQ!$Oy0DT!$Oy@DU!$OyDDVQDN!$Oy7!s@$O4SDWO!$Oy9!x7%!$O]/DW!$O]MDVO1SDX!$O]>D!1'T$2!~'$YQ!$OOBDV!$OOD!tD%Z!$OO5!s@%[O!$OOHBnQ!u20DYQ!$MEB!tm-!$M'8!te,!$M'&!t]:!$M'S!#7;&!$M'S!uZ4!$LuA!wI/!$Lu7!wA-!$Lu%!uZ4!tL'=QDX!$Lu,DYQ!$LgB!tL/!$Lg7!tL-!$Lg%!tL2!$LgS!vx+!$LgLDX!$Lg,DYQ!$LYB!uL/!$LY7!uL-!$LY%!uL4!t:+!$LKA!t:/!$LK7!t:-!$LK%!t:0!$LKS!v^+!$LKIDYQ!$L=B!u:-!$L=8!u:-!$L=%!u:2!$L=2!sx/!$L=7!sx,!$L=&!sx-!v20!$KsF!v2+DO1Q!$KB,!$JiBBy!tx/!$Hv8!tx-!$Hv%!tx/!$E'-B~Q!$CL1!$BkF!u2+JO1Q!$B:'D\O3Q!$Aa8!$A?F!s{+IO1Q!$@f,D]QC9O2SD^O2SD_!$@2,D_Q!$?\'D^!$?\2!$5x$DU!$=iL!t8$!$=i8DU!$=iGDCQC>O2QC?O2SD`!$:W2!s8%!$:W'D`!$:W7Da!$:W/!s5$;RO2SDbO2!s^$b!$:W+D`O!$:W'Dc!$=<+Dc!$=<0Dc!$=<FDCQCDO2QCEO2SDd!u64d!u61d!u69e!u61e!u6+f!u6&f!u6-d!u6-g!$<g7!y/+KO1Q!$<69D!$iK%!s1$QD\!$<6QDU!$<6~!$<6~!$<6~oQDC!$<6$CKQ!#sx@CrQDC!#smBCs!sK+!#`$<Ct!sK+!#sW~!#sW~!#sWBDCO2SDh!#Zp'!,4NESDjQ!#sW4DCO3SD!,4U5SDlQ!#sEyDm!#sE>!x%'!#hTpjQDlQ!#s3yDnQDn!#hB~!#hB'C~!v='!vb?C!sK+!tgp!#s$cD0!}sFD1!}s~!}s1!#rjq!};IoQ!#rj'!},9pQ!#rX~!#rX8!}&yoQDpQ!#rFzqQDq!}&~!}&,D7!zO~!zOS!#r;l!#r,$!#99'!#kXHD9Q!#qq'D;!v6$!{%5Q!#qO~!#qO8!z~f!wUX!#p1D!#puD!#pSKK!ww4!wyH?QD@!#pI+!#p/+M!x,7!x3-!#os%!s+$!4R\$g!s+$!4R1$i!s+$j!s+$!0PX$l!s+$!#nk/!#v$%DCO2!}a70!#nv~!#nvH!vF$nf0O1!to-1!#3R:!sT$e!sT$!t/G!sU$d!sUQc!sULi2o4C17!#t>$oi2p4C19!xm%pi2q4C2!sV&qi2r3C8!#9K$ri2s3C4!xE%!0U0$si2t3P18!tN$ti2u2P9!s2$u!#J1'!$@k$!#JW3i2v2P!#TT$v!#J]6!sR1w2P!t2%w!sR?!0Y^$x2UO!s2$xi2y4UPB!#w/$yi2z4UST!u5%zi2{3US!s3%{i2|3FRI!s3$|i2}3Pz!zu%}i2~3Pza!s3$~i303PinpB2130i315Pstr!zt$31i322P!xZ$32i333MO!s?%3i341T!s1$4i353MZ!s>%5!s9'63_H!vR$36i373HGR!s3$7i383_H!ul$38!v@D393_H!}q$39!sSE:3_H!z~$3:!sSE;3_H5!sS$;!sSC!xcD3<3_H4!ss$<!sSE=3_H3!sS$=!sSE>3_H!yf$3>!sSE?3_H1!sS$?!uwE@3_H!s3$3@!sSEA2_H!sR$A!zhD3B3Hfl!xv$Bi3C3HIN!s`$Ci3D4HOUT!s4$D!uDEE5H!zG%013E!tqEF3HPB!sS$F!sSEG3HHD!sS$G!sSEH3HPV!sS$H!sSEI2HW!sR$I!sREJ2HS!sR$J!sREK3Hsp!sS$K!sS=i3L2RF!wB$Li3M2Ch!s2$Mi3N2Cp!s2$Ni3O2Cw!s2$Oi3P3Hol!s}$Pi3Q3Hao!s3$Q!weER4Eout!sT$!|0FS3Ein!sS$S!ubET2Lh!sR$T!sREU2L!v5%U!sREV2Lw!sR$V!{+EW2HC!sR$!x<%=i3X2MF!s2$X!t8C!sL$>!sLH!}_FY3HR!tY%Y!sSC!wNC!sl$@!sLHA!xBEZ2Zs!sR$Z!sxHM!v/HN!sLHO!x/C!v{%i3[2MP!s2$[!w/E\2M!}E%\!tRH!#65E]3Hpb!sS$]!syHA!syE^3Har!sS$^!sSE_3Hsc!sS$_!sS'1!{X<`4El!3vk$3`i3a3Eh!s3%a!xxEb3Ew!sS%b!sS=i3c3HS!#;@$ci3d3HRZ!s3$d!t/Ee2H!#8&$e!u>+0!u>;f3Hs!t[%fi3g3Hlv!s3$gi3h4Hst!v[%hi3i3Hw!wc%ii3j3Hw!s@%ji3k3HRG!s3$ki3l3HDI!s3$li3m1X!s1$!4/T&3n2m!#<`$ni3o4reg!tH%oo").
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
