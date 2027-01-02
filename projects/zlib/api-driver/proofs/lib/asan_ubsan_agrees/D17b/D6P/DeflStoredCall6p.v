(*         (Part D, the plain twins,           ): deflate_stored on the dsl PLAIN image (D6P), the callee kits at the DI
   level for any frame with FR + 32 <= K: [call_tsb_g] (_tr_stored_block with any buf / len / last, on D6P's
   TrStored6p contract, whose frame is 32), [call_mcw] (memcpy from the window to next_out), [aw_finish] (the copy's
   z_stream and block_start stores, DeflKit6p.fp_finish with the window as the source), [emit_finish], the window copy
   kit and the extra state cells. The P twin of                      (                   , then the tsb call by hand).
   NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import DeflSlow6_1p DeflSlow6_4p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p TrStored6p TrFlushBits6p DeflBlkApi6p DeflKit6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require TrStored6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflStoredCall6p () := KReplay.lz_vm "#$HwI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!uf=Z00C!tR[4D17b3D6P9DeflKit6p2DIC9!suZ2E16MemRel9!s7$_outK!v`;4list02!w$<4prod!xX/!sF81!t-B1C56Stdlib6ZArith6BinInt1Z2le!sB<3sub!sC=add!z>>Z01C!tb15Logic3notI!s?72eq!u]>!z#'2!sb83and00!ww_7BitsLib2BR!y]a2DP5DPImg5psegs!v@@!}3H1!{=pFd!x?=mulC!}}x>ds_lit_bufsize!uGpRZ!u&y9ds_window!t-y7ds_prev!t+}head!t+}strm!w@~_!y?`!t-@<ds_hash!t1%!#3:e6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!vml9TreeM!s0$tree_len!t{i9dsl_pendA!#<ke6mapped!tgh8dsl_SIZE!sth=p!u[$ing_buf!uaf5cells!#<';3nat!#9c-!sE71!y4l6ZIface7arr_get!#9I|!vb/!u3wlen!ySip!#9@&!stg6p!#9-$!srjhea!|1aZ!#4h&z!#4hq6p!#9[$!tkg9zsl_input!#?cd!zF$BlkApi6p8zsl_outA!#@cn6RZmisc!syo3CST!uqr5rod6p!tspGDo!~$s3arr!#41x8cs!yi&!#Gx:6of_natC!#LC;length!tmy:cs_out_!#E:{<cs_avai!{f$!xuo<region_facts!#Ku<pow!#R4=t!#3>g6zp!#Cac!sr'5zp_in!vGo5dsh_K!~5jSlow6_1p6wf_lbs!tvo8apart_ijC4!wv&9micromega;ZifyClasses;rew_iff!zr$!#U>1Peano2lt!siB5mkrelI!#@y?0!yM34Znat5Nat2Z6inj_l!#ZM2!#WH+1!sb>9is_nonneg!zV<>pow_po!sN'!#Ws74True!ts5!sj+:pow!sf+!v'4:ZM!v6,!s_$!x'$!#^z-!#[h70K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!#b3>!sF$1!t@A=!t@0C!y7<4fin!#E9_:FillWinMem5apar!#<?,5Lists7ListDef3n!#<;]!#@s8:zr_!#:,$sK!#bX;1C;!tC_2DP2Zd4DS6pBds6p!#Gl&!sJ%!t&l9!t&$!#Q{b!#Q$%:in_frangesK!#43L2!|;D5Psatz06!sOK2!tLN1!#59?3!sD@2!#59E8!sJF6!sJF5!#3|D2!#3|H3!spE3!t_F2!smE4!smF3!#lf8or!#:;3!s@%5False!#lF`!zm&<disj!zo>!uD27!#B2o4p@!#_g$!sJ%!#rm$!vLD7!#pM76eq_!#6Ma!v1&?cell!taA!v425!tDg!t>+_tra!#am`!sy&@!sy,weake!#H1pin_Fd!#4<J5!sOK7C!#}s?;bv_unsigned!#HWoRZ!#9K%!#WTnin_GDo!#RD;4and!#y==le!sC?tbC8!tyZ7CatExec6wbyte!z$`:SymEx2Expr2zw!#@Zi6f!tf%!#V<;to_na!#dny:set!#u6b!#PN<wsz!s|vhsz!wAj=!wA%_!#Yv%!}k5!#Pa-7!#QL%!#|#=ax!#7S77iff_sym!#PB=7inj!t'$!tRA5mkapp!sK68ZifyInst@!#\Z$_!yK%_eq!t}<8max_spe!#b>o8!#p{$_i!~e<3fs!#eSr3ZRF!t>=sn!#6:o9BR_st_far!xZ88!#=/$_!sD:!#W|$fl!xVB6!xV$2!sLB3inj!xz?7Inj_Z_Z!#DSH1!t<B8or_morph!#=Be;sub!#Be&!tEB9and!tFe!~S-B!#A#$!#8\$_!#6z$!#6Zj7ZChkAdl4bnt!t~k9!t~%ex!#h/<8leb!~%$!#U@;8BoolSpec!#\?=8lt!sl%C3!#?{$7tactics<f_equal_help!#@iJ4!#Dw=3Pol!$9b-!$5&53!v\j:!#81%nth!#X5A2!{>fA!yr&rite_other!#gYgA!#vR,_frame!s}h8z!$$\&!#?Bw9!#n8$pu!#f'B6eq_iff!#7Lo!#v9$_st!xDg!#4\,_lat!xDa!#Ku&!s{/here".
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Local Ltac lia_ap1 Hx Hin K1 K2 := first [ match goal with D : _ \/ _ |- _ => clear - Hx Hin D K1 K2; lia end | lia ].   (*                    p2: try each disjoint-regions fact alone; falls back to lia *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* tr_stored_block keeps the window, prev, head, strm and the sizes, for any buf / len / last *)
Lemma tsbg_window : forall s buf len last, ds_window (tr_stored_block s buf len last) = ds_window s.
Proof using . intros. exact (k_tr_stored_block ds_window true true keeps_window eq_refl s buf len last). Qed.
Lemma tsbg_prev : forall s buf len last, ds_prev (tr_stored_block s buf len last) = ds_prev s.
Proof using . intros. exact (k_tr_stored_block ds_prev true true DeflSlow6_1p.keeps_prev eq_refl s buf len last). Qed.
Lemma tsbg_head : forall s buf len last, ds_head (tr_stored_block s buf len last) = ds_head s.
Proof using . intros. exact (k_tr_stored_block ds_head true true DeflSlow6_1p.keeps_head eq_refl s buf len last). Qed.
Lemma tsbg_strm : forall s buf len last, ds_strm (tr_stored_block s buf len last) = ds_strm s.
Proof using . intros. exact (k_tr_stored_block ds_strm true true keeps_strm eq_refl s buf len last). Qed.
Lemma tsbg_sizes : forall s buf len last, DeflSlow6_1p.ds_sizes (tr_stored_block s buf len last) = DeflSlow6_1p.ds_sizes s.
Proof using . intros. exact (k_tr_stored_block DeflSlow6_1p.ds_sizes true true DeflSlow6_1p.keeps_sizes eq_refl s buf len last). Qed.

(* pointwise algebra of byte writes: P's code stores the same cells as U's in another order, and DI only looks at a
   memory pointwise, so a reordered store sequence keeps DI (DI_ptw below) *)
Lemma wbytes_ext : forall bs (m m' : word -> option byte) (a : word), (forall y, m y = m' y) ->
  forall x, wbytes m a bs x = wbytes m' a bs x.
Proof using .
  induction bs as [|b r IH]; intros m m' a E x; cbn [wbytes]; [apply E|].
  apply IH. intros y. destruct (bv_eqb y a); [reflexivity | apply E].
Qed.

Lemma wbytes_out : forall bs (m : word -> option byte) (a x : word),
  bv_unsigned a + Z.of_nat (length bs) <= 2 ^ 64 ->
  ~ (bv_unsigned a <= bv_unsigned x < bv_unsigned a + Z.of_nat (length bs)) -> wbytes m a bs x = m x.
Proof using .
  intros bs m a x Hn Hx. destruct (Z_lt_le_dec (bv_unsigned x) (bv_unsigned a)) as [L|L].
  - apply wbytes_below; lia.
  - apply wbytes_above; lia.
Qed.

Lemma wbytes_in_indep : forall bs (m m' : word -> option byte) (a x : word),
  bv_unsigned a + Z.of_nat (length bs) <= 2 ^ 64 -> bv_unsigned a <= bv_unsigned x < bv_unsigned a + Z.of_nat (length bs) ->
  wbytes m a bs x = wbytes m' a bs x.
Proof using .
  induction bs as [|b r IH]; intros m m' a x Hnw Hx; cbn [length] in *; [lia|].
  cbn [wbytes].
  destruct (Z.eq_dec (bv_unsigned x) (bv_unsigned a)) as [E|E].
  - assert (Hxa : bv_eqb x a = true) by (unfold bv_eqb; apply Z.eqb_eq; exact E).
    destruct r as [|b' r'].
    + cbn [wbytes]. rewrite Hxa. reflexivity.
    + cbn [length] in Hnw.
      assert (Hu1 : bv_unsigned (a + 1) = bv_unsigned a + 1) by (apply u_add1; lia).
      rewrite !wbytes_below by (cbn [length]; lia). rewrite Hxa. reflexivity.
  - pose proof (bv_unsigned_in_range 64 x) as Hxr. change (bv_modulus 64) with (2 ^ 64) in Hxr.
    assert (Hu1 : bv_unsigned (a + 1) = bv_unsigned a + 1) by (apply u_add1; lia).
    apply IH; lia.
Qed.

Lemma wbytes_swap : forall (m : word -> option byte) (a1 a2 : word) b1 b2 x,
  bv_unsigned a1 + Z.of_nat (length b1) <= 2 ^ 64 -> bv_unsigned a2 + Z.of_nat (length b2) <= 2 ^ 64 ->
  (bv_unsigned a1 + Z.of_nat (length b1) <= bv_unsigned a2 \/ bv_unsigned a2 + Z.of_nat (length b2) <= bv_unsigned a1) ->
  wbytes (wbytes m a1 b1) a2 b2 x = wbytes (wbytes m a2 b2) a1 b1 x.
Proof using .
  intros m a1 a2 b1 b2 x H1 H2 Hd.
  destruct (Z_lt_le_dec (bv_unsigned x) (bv_unsigned a2)) as [L2|L2];
    [| destruct (Z_lt_le_dec (bv_unsigned x) (bv_unsigned a2 + Z.of_nat (length b2))) as [U2|U2]].
  2: { (* x in the second range *)
       rewrite (wbytes_in_indep b2 (wbytes m a1 b1) m a2 x) by lia.
       rewrite (wbytes_out b1 (wbytes m a2 b2) a1 x) by lia. reflexivity. }
  all: rewrite (wbytes_out b2 (wbytes m a1 b1) a2 x) by lia.
  all: destruct (Z_lt_le_dec (bv_unsigned x) (bv_unsigned a1)) as [L1|L1];
    [| destruct (Z_lt_le_dec (bv_unsigned x) (bv_unsigned a1 + Z.of_nat (length b1))) as [U1|U1]].
  all: first [ rewrite (wbytes_in_indep b1 m (wbytes m a2 b2) a1 x) by lia; reflexivity
             | rewrite (wbytes_out b1 m a1 x) by lia; rewrite (wbytes_out b1 (wbytes m a2 b2) a1 x) by lia;
               rewrite (wbytes_out b2 m a2 x) by lia; reflexivity ].
Qed.

(* gp / tp (x3 / x4) are not in LZ_CLOB: the compositions carry them from the entry registers r0 *)
Definition K34 (r0 R : bvmap 5 word) : Prop := getr R 3 = getr r0 3 /\ getr R 4 = getr r0 4.

Lemma K34_via : forall r0 R R' (L : list reg), K34 r0 R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  reg_in 3%bv L = false -> reg_in 4%bv L = false -> K34 r0 R'.
Proof using . intros r0 R R' L [A3 A4] Hfr H3 H4. split; [rewrite (Hfr _ H3); exact A3 | rewrite (Hfr _ H4); exact A4]. Qed.

Lemma K34_refl : forall R, K34 R R.
Proof using . intros R. split; reflexivity. Qed.

Lemma K34_trans : forall r0 R1 R2, K34 r0 R1 -> K34 R1 R2 -> K34 r0 R2.
Proof using . intros r0 R1 R2 [A B] [C D]. split; congruence. Qed.

Section Glue.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z).
Hypothesis MEMCPY : memcpy_run6p.
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - FR).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp K FR.
Hypothesis HK32 : FR + 32 <= K.
Hypothesis HFR0 : 0 < FR.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp K FR).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.Fd S p zp ds sp K) mem S p PBL).
Local Abbreviation Fd := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.Fd S p zp ds sp K).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp K FR).
Local Abbreviation GDo := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GDo S p zp ds sp K FR).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp K FR).
Local Abbreviation RZmisc := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.RZmisc ROM mem S p zp ds sp K FR).
Local Abbreviation CST := (DeflKit6p.CST ds).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp K FR).
Local Abbreviation RZ_agree := (DeflKit6p.RZ_agree ROM mem S p zp ds flush ra sp K FR HH).
Local Abbreviation in_GDo := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.in_GDo S p zp ds sp K FR).
Local Abbreviation in_Fd := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.in_Fd S p zp ds sp K).

Let HL : ZRH6p K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, dsl_SIZE, zsl_SIZE in H.
Local Ltac mappedF i H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH i ltac:(lia)) as H; unfold ZRF in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, dsl_SIZE, zsl_SIZE in H.

(* ------------------------------------------------------------------ *)
(* _tr_stored_block(s, buf, len, last) at the DI level                 *)
(* ------------------------------------------------------------------ *)

Definition Ftsb : franges := [(S, ds6p_SIZE); (PB, PBL); (SP - 32, 32)].

Lemma call_tsb_g : forall regs m1 m X (ra' : word) (buf : option Z) (bufp len last : Z),
  DI m1 m X -> ret_ok ra' -> BINV PBL X -> ds_pending (tr_stored_block X buf len last) <= PBL ->
  0 <= last <= 1 -> 0 <= len < 2 ^ 32 ->
  match buf with
  | None => bufp = 0 /\ len = 0
  | Some off => bufp = W + off /\ 0 <= off /\ off + len <= 2 * ws
                /\ (forall j, off <= j < off + len -> 0 <= arr_get (ds_window X) j < 256)
  end ->
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw SP -> getr regs 1 = ra' ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f__tr_stored_block) : word) m s6p_rom) (mkst R ra' m' s6p_rom)
    /\ DI m1 m' (tr_stored_block X buf len last)
    /\ (forall a w v, cell DPImg.psegs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell DPImg.psegs m' a w v)
    /\ (forall r : reg, reg_in r SB_CLOB = false -> getr R r = getr regs r).
Proof using HFR0 HK32 HWF MEMCPY.
  intros regs m1 m X ra' buf bufp len last HDI Hret HBI Hroom Hlast Hlen Hbuf P10 P11 P12 P13 P2 P1.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  unfold mapped in MF.
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (BA1 & BA2 & BA3 & _). pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws.
  apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05. apartF 1%nat 5%nat A15.
  apartF 0%nat 2%nat A02. apartF 1%nat 2%nat A12. apartF 2%nat 5%nat A25.
  assert (HBRH : BRH Ftsb S p PBL).
  { unfold BRH, Ftsb, ds6p_SIZE, dsl_SIZE. split; [lia|]. split; [lia|]. split; [lia|].
    split; [intros x Hx; cbn; lia|]. split; [intros x Hx; cbn; lia|]. split; [intros x Hx; cbn; lia|]. intros x Hx; cbn; lia. }
  assert (Hcf : call_frame Ftsb m S PB PBL SP 32).
  { unfold call_frame, Ftsb, ds6p_SIZE, dsl_SIZE. split; [lia|]. split; [intros x Hx; cbn; lia|].
    split; [intros x Hx; apply MF; lia|]. split; lia. }
  assert (Hsrc : tsb_src Ftsb m p X buf bufp len).
  { intros Hnz. destruct buf as [off|]; [| exfalso; destruct Hbuf as [_ E]; exact (Hnz E)].
    destruct Hbuf as (Hbp & Ho & Hol' & Hwb).
    exists off. split; [reflexivity|]. split; [exact Hbp|]. split; [exact Ho|]. split; [rewrite Lw; exact Hol'|].
    split; [exact Cw|]. split; [exact Hwb|]. split; [lia|]. split; [rewrite Lw; lia|].
    rewrite Lw. unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia_ap1 Hx Hin HK32 HFR0. }
  (* 1.4 (      ): _tr_stored_block stores bi_used (S + 5944, 4), so its 1.4 walk asks that the frame cover that cell
     (flush's 1.4 caller D6P/Defl6_5bp gives the same argument) *)
  destruct (TrStored6p.tr_stored_block_run6p_ok Ftsb m m S p PBL X ra' regs SP buf bufp len last MEMCPY HBRH
              ltac:(unfold Ftsb; apply sub_franges_here; unfold ds6p_SIZE, dsl_SIZE; lia) Hret
              (BR_self DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc _ Ftsb _ _ _ _ _ _ HB)
              HBI Hroom Hlast Hlen Hcf Hsrc P10 P11 P12 P13 P2 P1)
    as (R & m' & Hms & HB' & Hfr). unfold A6P_TR_STORED_BLOCK in Hms. symex_pc_lit_in Hms.
  destruct (BR_back DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.Fd Ftsb mem S p PBL m m' X _ HB HB') as [HB2 Hag].
  { unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.in_Fd; lia. }
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & _ & _ & HGR').
  exists R, m'. split; [exact Hms|].
  assert (HFM : forall x : word, in_franges Ftsb (bv_unsigned x) -> m x <> None).
  { unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; [apply MS; exact Hx | apply MP; exact Hx | apply MF; lia]. }
  split.
  { split; [exact HB2|].
    pose proof (tsbg_sizes X buf len last) as Esz. unfold DeflSlow6_1p.ds_sizes in Esz.
    assert (Esz1 : ds_w_size (tr_stored_block X buf len last) = ds_w_size X) by congruence.
    assert (Esz2 : ds_hash_size (tr_stored_block X buf len last) = ds_hash_size X) by congruence.
    assert (Esz3 : ds_lit_bufsize (tr_stored_block X buf len last) = ds_lit_bufsize X) by congruence.
    split; [| rewrite Esz1, Esz2, Esz3; exact (conj Ews (conj Ehs Elbs))].
    rewrite tsbg_window, tsbg_prev, tsbg_head, tsbg_strm.
    eapply (RZ_agree m1 m m' _ _ _ _ Ftsb HR Hag); try exact HGR'; try exact HFM.
    - unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.in_GDo; lia.
    - unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia_ap1 Hx Hin HK32 HFR0.
    - apartF 1%nat 3%nat A13. apartF 3%nat 5%nat A35. apartF 0%nat 3%nat A03. unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia_ap1 Hx Hin HK32 HFR0.
    - apartF 1%nat 4%nat A14. apartF 4%nat 5%nat A45. apartF 0%nat 4%nat A04. unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia_ap1 Hx Hin HK32 HFR0.
    - apartF 1%nat 6%nat A16. apartF 5%nat 6%nat A56. apartF 0%nat 6%nat A06. unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia_ap1 Hx Hin HK32 HFR0.
    - apartF 1%nat 8%nat A18. apartF 5%nat 8%nat A58. apartF 0%nat 8%nat A08. unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia_ap1 Hx Hin HK32 HFR0.
    - apartF 1%nat 7%nat A17. apartF 5%nat 7%nat A57. apartF 0%nat 7%nat A07. unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia_ap1 Hx Hin HK32 HFR0. }
  split; [| exact Hfr].
  intros a w v Hc Ha1 Ha2.
  apply (cell_agree_out DPImg.psegs Ftsb m m' a w v Hag); [| lia | lia | exact Hc].
  unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* memcpy(next_out, window + block_start, n) and the stores after it    *)
(* ------------------------------------------------------------------ *)

Lemma call_mcw : forall regs m1 m X (n : nat) (ra' : word),
  DI m1 m X -> ret_ok ra' ->
  let len := Z.of_nat n in
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  0 <= ds_block_start X -> ds_block_start X + len <= 2 * ws -> len <= cs_avail_out (ds_strm X) ->
  getr regs 1 = ra' -> getr regs 10 = zw (OUTB + olen) -> getr regs 11 = zw (W + ds_block_start X) -> getr regs 12 = zw len ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_memcpy) : word) m s6p_rom)
           (mkst R ra' (wbytes m (zw (OUTB + olen)) (fbytes (arr_get (ds_window X)) (ds_block_start X) n)) s6p_rom)
    /\ getr R 10 = zw (OUTB + olen)
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r).
Proof using HWF MEMCPY.
  intros regs m1 m X n ra' HDI Hret len olen Hbs0 Hbs1 Hla P1 P10 P11 P12.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & _ & _ & _ & _ & _ & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol). pose proof HM as (_ & _ & _ & _ & HGR).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws. mappedF 7%nat M7. apartF 2%nat 7%nat Ap27.
  rewrite Lw in Cw.
  destruct (MEMCPY m regs (OUTB + olen) (W + ds_block_start X) n (fbytes (arr_get (ds_window X)) (ds_block_start X) n) ra'
              ltac:(apply (cells_rdn DPImg.psegs m W (2 * ws)); [exact Cw | lia | fold len; lia | lia | lia])
              ltac:(lia) ltac:(fold len; lia) ltac:(lia) ltac:(fold len; lia) ltac:(fold len; lia)
              ltac:(intros x Hx; apply HGR; apply M7; fold len in Hx; lia) Hret P1 P10 P11 P12)
    as (R & Hms & R10 & Hfr). symex_pc_lit_in Hms.
  exists R. split; [exact Hms|]. split; [exact R10 | exact Hfr].
Qed.

Lemma aw_finish : forall m1 m X (n : nat) (vtot : Z),
  DI m1 m X ->
  let len := Z.of_nat n in
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let l := arr_slice (ds_window X) (ds_block_start X) len in
  let M0 := wbytes m (zw (OUTB + olen)) (fbytes (arr_get (ds_window X)) (ds_block_start X) n) in
  let M1 := wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len)) in
  let M2 := wbytes M1 (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)) in
  let M3 := wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 vtot) in
  let M4 := wbytes M3 (zw (S + 152)) (Z_to_le_bytes 8 (ds_block_start X + len)) in
  0 <= len -> len <= cs_avail_out (ds_strm X) -> 0 <= ds_block_start X -> ds_block_start X + len <= 2 * ws ->
  0 <= cs_total_out (ds_strm X) -> vtot mod 2 ^ 64 = (cs_total_out (ds_strm X) + len) mod 2 ^ 64 ->
  DI m1 M4 (awpost X len).
Proof using HWF.
  intros m1 m X n vtot HDI len olen l M0 M1 M2 M3 M4 Hlen0 Hla Hbs0 Hbs1 Htot Evt.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  assert (Hl : Z.of_nat (length l) = len) by (subst l; unfold arr_slice; rewrite arr_slice_nat_length; lia).
  set (st' := cs_emit (ds_strm X) l).
  assert (Eol' : Z.of_nat (length (cs_out_rev st')) = olen + len).
  { subst st' olen. unfold cs_emit. dsred. rewrite List.rev_append_rev, length_app, length_rev. lia. }
  destruct (DeflKit6p.DI_out_write ROM mem S p zp ds flush ra sp K FR HH m1 m X (fbytes (arr_get (ds_window X)) (ds_block_start X) n) HDI
              ltac:(rewrite fbytes_length; fold len; lia)) as (HB0 & Cw0 & Cp0 & Ch0 & Zs0 & Zi0 & Zo0 & HMf & _).
  fold olen M0 in HB0, Cw0, Cp0, Ch0, Zs0, Zi0, Zo0, HMf.
  pose proof (HMf st' ltac:(rewrite Eol', fbytes_length; fold len; lia)) as HM0. clear HMf.
  pose proof (memcpy_dst_cells' m (OUTB + olen) (fbytes (arr_get (ds_window X)) (ds_block_start X) n)) as Cnew0. fold M0 in Cnew0.
  pose proof HM0 as (_ & _ & _ & _ & HGR0). mappedF 6%nat M6'. mappedF 7%nat M7.
  pose proof (zsl_upd_next_out_emit DPImg.psegs M0 strm zp S (ds_strm X) l Zs0 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs1.
  rewrite Hl in Zs1. fold olen in Zs1. change (wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len))) with M1 in Zs1.
  assert (HB1 : BRm M1 X) by (apply (DeflKit6p.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB0 | lia | cbn; lia]).
  assert (HM1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.RZmisc m1 M1 st').
  { apply (DeflKit6p.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM0 | lia | cbn; lia | intros x Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.in_GDo; cbn in Hx; lia | lia | intros x Hx; apply HGR0; apply M6'; cbn in Hx; lia]. }
  pose proof (zsl_upd_avail_out DPImg.psegs M1 strm zp S (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len) Zs1 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs2.
  change (wbytes M1 _ _) with M2 in Zs2.
  assert (HB2 : BRm M2 X) by (apply (DeflKit6p.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB1 | lia | cbn; lia]).
  assert (HM2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.RZmisc m1 M2 st').
  { apply (DeflKit6p.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM1 | lia | cbn; lia | intros x Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.in_GDo; cbn in Hx; lia | lia | intros x Hx; apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  assert (EM3 : M3 = wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (wrap64 (cs_total_out (ds_strm X) + len)))).
  { subst M3. f_equal. apply Z_to_le_bytes_mod_eq. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64).
    rewrite Evt, wrap64_mod, Z.mod_mod by lia. reflexivity. }
  pose proof (zsl_upd_total_out DPImg.psegs M2 strm zp S (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)) Zs2 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs3.
  rewrite <- EM3 in Zs3.
  assert (HB3 : BRm M3 X) by (apply (DeflKit6p.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB2 | lia | cbn; lia]).
  assert (HM3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.RZmisc m1 M3 st').
  { apply (DeflKit6p.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM2 | lia | cbn; lia | intros x Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.in_GDo; cbn in Hx; lia | lia | intros x Hx; do 2 apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  assert (OTH : forall P nn (f : Z -> Z) (w : nat), Z.of_nat w <= Z.of_nat w ->
            (P = W /\ nn = 2 * ws /\ (w = 1)%nat) \/ (P = PV /\ nn = ws /\ (w = 2)%nat) \/ (P = HD /\ nn = hs /\ (w = 2)%nat) \/ (P = INP /\ nn = ILEN /\ (w = 1)%nat) ->
            cells DPImg.psegs M0 P (Z.of_nat w) w nn f -> cells DPImg.psegs M3 P (Z.of_nat w) w nn f).
  { intros P nn f w _ HP Hc. pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs.
    apartF 2%nat 6%nat Ap26. apartF 3%nat 6%nat Ap36. apartF 4%nat 6%nat Ap46. apartF 6%nat 8%nat Ap68.
    destruct HP as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]]; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *;
      (do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]); exact Hc). }
  pose proof Cw0 as Cw0'. pose proof Cp0 as Cp0'. pose proof Ch0 as Ch0'. pose proof Zi0 as Zi0'.
  rewrite Lw in Cw0'. rewrite Lp in Cp0'. rewrite Lh in Ch0'. unfold zsl_input in Zi0'. rewrite Ein in Zi0'.
  pose proof (OTH W (2 * ws) _ 1%nat ltac:(lia) ltac:(left; auto) Cw0') as Cw3.
  pose proof (OTH PV ws _ 2%nat ltac:(lia) ltac:(right; left; auto) Cp0') as Cp3.
  pose proof (OTH HD hs _ 2%nat ltac:(lia) ltac:(right; right; left; auto) Ch0') as Ch3.
  pose proof (OTH INP ILEN _ 1%nat ltac:(lia) ltac:(right; right; right; auto) Zi0') as Zi3.
  assert (Zo3 : cells DPImg.psegs M3 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
  { assert (Zo0' : cells DPImg.psegs M0 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
    { intros i Hi. rewrite DeflKit6p.cs_output_emit. cbn beta.
      destruct (Z_lt_le_dec i olen) as [Hlo|Hhi].
      - rewrite app_nth1 by (rewrite DeflKit6p.length_cs_output; lia). apply Zo0. lia.
      - rewrite app_nth2 by (rewrite DeflKit6p.length_cs_output; lia). rewrite DeflKit6p.length_cs_output.
        specialize (Cnew0 ltac:(lia) ltac:(rewrite fbytes_length; fold len; lia) (i - olen) ltac:(rewrite fbytes_length; fold len; lia)).
        cbn beta in Cnew0. rewrite DeflKit6p.fbytes_nth_mod in Cnew0 by lia.
        replace (Z.of_nat (Z.to_nat (i - olen))) with (i - olen) in Cnew0 by lia.
        replace (OUTB + olen + 1 * (i - olen)) with (OUTB + 1 * i) in Cnew0 by lia.
        replace (Z.to_nat i - length (cs_out_rev (ds_strm X)))%nat with (Z.to_nat (i - olen)) by lia.
        subst l. unfold arr_slice. rewrite arr_slice_nat_nth by lia.
        replace (ds_block_start X + Z.of_nat (Z.to_nat (i - olen))) with (ds_block_start X + (i - olen)) by lia.
        apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cell_mod DPImg.psegs _ _ _ _)). change (2 ^ (8 * Z.of_nat 1)) with (2 ^ 8). exact Cnew0. }
    apartF 6%nat 7%nat Ap67.
    do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]). exact Zo0'. }
  assert (HD3 : DI m1 M3 (set_strm X (cset_total_out (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len))
                                         (wrap64 (cs_total_out (ds_strm X) + len))))).
  { split; [exact HB3|]. split; [| dsred; exact HS3]. dsred. unfold RZ, DeflKit6p.RZ.
    rewrite Lw, Lp, Lh. split; [exact Cw3|]. split; [exact Cp3|]. split; [exact Ch3|]. split; [exact Zs3|].
    split; [unfold zsl_input; dsred; unfold cs_emit; dsred; rewrite Ein; exact Zi3|].
    split; [unfold zsl_outA; dsred; replace (Z.of_nat (length (cs_out_rev (cs_emit (ds_strm X) l)))) with (olen + len)
              by (unfold cs_emit; dsred; rewrite List.rev_append_rev, length_app, length_rev; lia); exact Zo3|].
    split; [eapply DeflKit6p.RZmisc_eqo; [exact HM3 | subst st'; dsred; reflexivity]|].
    unfold CST, DeflKit6p.CST. dsred. unfold cs_emit; dsred. rewrite List.rev_append_rev, length_app, length_rev.
    repeat split; try assumption; lia. }
  unfold awpost. cbv zeta. subst M4.
  eapply DI_eqst; [apply (DeflKit6p.DI_st_block_start _ _ _ _ _ _ _ _ _ _ _ HH); [exact HD3 | reflexivity]|].
  dsred. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* the emit after read_buf(strm, next_out, len): the bytes are already at next_out (ReadBuf6u.call_rbo); next_out +=
   len, avail_out -= len, total_out += len make them part of the output *)
(* ------------------------------------------------------------------ *)

(* a write that only touches a piece of the callee area keeps DI (D6U/ReadBuf6u's, on the P kit) *)
Lemma DI_agree_frame : forall m1 m m' X (a n : Z),
  DI m1 m X -> agree_out [(a, n)] m m' -> sp - K <= a -> a + n <= sp - FR -> 0 <= n ->
  (forall x, m x <> None -> m' x <> None) -> DI m1 m' X.
Proof using HWF.
  ltac2:(KReplay.run1z (kr_t_DeflStoredCall6p ()) [] "#+|Zp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q!s%$g002]g004CS1=Q1=g004aS1>p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kp,2FRf5f4f2O<g0060S1?g007=S1@g007]Q!s}$O2S1Ag008=S1B!s9%f2f1O4g008]S1CQ1AO1S1DO3f5f4O3g009=S1Eg009YS1F!t@+O2S1Gf3O2Q!sC$:6S1Hf4!s7%!sL'2FRO2!sH+SS1If4O2Q!v5$;1S1Jg00;JS1KQ1;f:f0O1g00;dS1LQ!vD%MO3O1Q1JQ!sI'1O1Q!s<%!v^%i201xpB1120f5Q!vMR;f:f8!vM$<FS1Ng00<aS1Og00=hS1Pg00?5S1Q!xe/?SS1R!s4$!s++!s%2!y<+RQ!y7'SO1S1TO1S1UO1!s$,S1V!s5/!s9%WQ!t?-!sw-RQ1VO1S1X!sW3Y!sW7RQ!sO5Zg00@8!v3>O6S1[!vY1g00AGS1\g00AdS1]!sW$O1!tA$!{]$^O2S1_f;f9O;Q!va$CIS1`!wMP<f;g00DXS1af9!xq$F8S1b!s2&GVS1c!s2&I4S1df9O1O?Q1N!y'$=g00JRS1ef9O1Q1e!tp&O3!sG/L2S1f!sG%f!sG-K!{g$]!s?%!uR'O3O2!zs%!ycQ=f;f:O<f0Q1OQ1PQ1WQ1YQ1ZQ!vr3Q1_f=f;!vN$Q!vIR?f>Q1af<O1Q1b!s,%c!s,%df<!v50Q1e!s?%!v06Q1f!sB%!v'7<!v'9!tyT@f?Q1af=!ty%!s,$c!s,%df=!ty4=!ty>=!ty;=!ty5!w|SAf?f>!w|%!uUQBfAQ1af?!uU%!s,$c!s,%df?!uU4@!uU>@!uU;@!uU5g00MU!ytDCfAf5O<!}F%N`S1g!sY/fC!sR'fAO8!sK%P1S1hQ1P!sB%fAO4!s>%QAS1ifAO1!s5%R^S1j!sM'p!sM&Q1?!tT+fC!uS$g00SmS1k!su%g00U7S1l!un&kfCg00VES1mp,1pO1Q1_O3Q19!#86'!sr&0O!#8:&S1n!#8S+E!#8S3!#8N$!zh%!s$'!t9$!un1D!un+B!un$Q!ui%!s=$fB!uB&ifB!ud$Q!u_%D!sV&!u_4D!uD+!sf$Q!uU-DQ!uP5!u6-F!u6F!{,SFfDfC!{,%!uj1F!uj+D!uj/G!uj$E!uj+E!uj/G!sV$E!uj5G!uY+G!uj3G!ujAI!ujH!tl'H!tl$F!tl+F!tl/H!tl$F!tl5H!t[+H!tl3H!tlAJ!tlD!wVSJfHfG!wV%!uH$J!uH$H!uH+I!uH/K!uH$I!uH5K!u7+K!uH3K!uHAM!uHF!tW$J!tW/L!tW$J!tW5L!tF+L!tW3L!tWAN!tWB!vwSNfLfK!vw%ifL!u3/O!u3$M!u35O!tz+O!u33O!u3AQ!u3D!tK'P!tK$N!tK5P!t:+P!tK3P!tKAR!tK@!vVSRfPfO!vV%!u#$R!u#$P!u#5S!tn+S!u#3S!u#AU!u#B!t61T!s}+T!t63T!t6AV!t6>!v5SVfTfS!v5%!tj-V!tY+W!tj3W!tjAY!tj@!sh$X!sy3X!syAZ!sy<!ucSZfXfW!uc%kfZ!tU3[!tUA]!tU>!sf$\!sfA^!sf:!u;S^f\f[!u;'^!tBAa!tB:fR!#HrF`f^!#Hr%!#<A0a!sK'f_!#<A-!s=$f_!#81'_O!#Ak%WXS1o!sH$!t|-QQ13O1g00XaS1pg00Y@S1q!u>$g00Y_S1r!#L%$[7S1sf_O1O2O7!t%$!#LB%\\S1tQ1=Q!sE'!uy&!|u1a!xN+a!x_3a!v[Ac!#BEI!x,Qcfaf`!#@76c!vt+a!vt/d!vt$b!vt+b!vt$Q!vo%d!vo4Q1pQ!ve&Q!v`$Q1sfb!v[2Q!vV+b!vV<d!vE+d!vV3d!vVAf!#EuL!uX$e!uX$c!uX+c!uX/e!uXIc!uX<c!uX<e!uG+e!uX3e!uXAg!#F?ugfefd!#Ag,g!v4$e!v4+f!v4/h!v4If!v4<f!v4<h!u{+h!v43h!v4Aj!#FaJifg!uC/i!uCIg!uC<g!uC<i!u2+i!uC3i!uCAk!#G8skfifh!#C?&i!uw/l!uwIj!uw<j!uw<!uf,l!uw3l!uwAn!#GgH!u7$m!u7Ik!u7<k!u7<m!t~+m!u73m!u7Ao!#HGqofmfl!x-%!uk$o!ukIm!uk<n!uk<p!uZ+p!uk3p!ukAr!#I#F!tU1o!tU<q!tD+q!tU3q!tUAs!#I1osfqfp!w@%!u11q!u1<t!tx+t!u13t!u1Av!u1@fc!#^eRvfuQ1afsO1Q1b!s,%c!s,%dfs!#^e'!yh$vg00^4S1u!ym;!un%aft!un%r!s5/!yy&!so+_BS1v!so-2!#kS'w!sw$!sz%O1S1x!t#'b!t#1b!t#9`NS1y!t#'wQ!se,c!se1c!se-g00aZS1z!sj'bkS1{!sj%!vW&1SQ1d!sX$6!sV%d7S1|!sV$!sH$!sD'4!sD%eFS1}!sA23!sA%f^S1~!wiPwfv!sj'<g00h1S20!sN$!v{&!v%&!uI&!sQ'5O!#:v/!{9Qxfvfu!#3S,xQ!xdEv!xd1v!wc3yQ!x_,!w^/bfw!xE1w!s`6!x@:!s`0c!s`0z!s`&!x67w!x6&Q!x1%y!wn+w!x1&Q1}!s<2!}U%!x#Qzfy!se'<Q!wz-w!wz%!s,$!u'$!sL'!wz2!uv'z!vX<x!vX1x!vX3z!vX<!s`0c!s`0z!s`&!vX7x!vX1z!vB+x!vX-!s<1!vXW{fz!se'!vX0x!vX%!s,$!u'$!sL'5!{R]|fzfy!{R-|!w4<z!w41z!w43}!w4<{!w41{!w43}!w49{!w41}!vv+{!w4-!s<1!w4W~f}!se'!w40{!w4%!s,$!u'$!sL'5!zd7~!ut<|!ut1|!ut3~!ut9|!ut1~!u^+|!ut-!s<1!utVp+01@f~!sh'!uw0|!uw%!s,$!u-$!sL'5!z'Zp+01Af~f}!z-,!s9$!vY<~!vY1~!vY2p+01B!v\8!uM$!v_0!sR$!vL'!sE'!ve&!sB8!vkZC!tc&!sn+!vq/!s:&Q1b!s0+c!s0+!sX+5!yt0!u_'C!u_<A!u_4C!uC/A!u_1!sB4!u_ZD!tc&!sn+!u_3A!u_+A!u_+A!u_+A!u_,!y\VEp!w1+!yb%!vD'E!vD<C!vD4F!v$/D!vD1!sB4!vDZG!ss$!sn-!vD3D!vD+D!vD+D!vD+D!vD/!u1-G!tm/E!u11!sB4!u1ZH!ss$!sn-!u13E!u1+E!u1+E!u1+E!u1'!xMVIp!vY+!xM%!un'I!uR/G!un1J!sB/H!un]K!ss$!sn-!un3H!un+H!un+H!un+H!un,!th'K!th/I!th]L!ss$!sn-!th3I!th+I!th+I!th+I!th%!wVVMp!v6+!wV%!uM$M!uM/K!uM]Op+01N!sn&L!uM6L!uM+L!uM+L!uM+L!uM'!tJW!yl$O!sp&M!tJ6M!tJ+M!tJ+M!tJ+MO1O5!voVQ!un,!vo%!u/T!sm%!tU&O!u/$1Ng00iAS21!sG$O1Q1N!s}&!s6+Q1?g00jVS22!t4C!t&&PO1O8p+01S!sl%!#TX%!s3$Q1Gp,1K!#TV3p+01T!#Vd@!w+1Q!w++Q!w++Q!w++Q!w+ZU!u,-<!tR%f0Q!v=%T!v=2U!v='Q!v8LS!v8'V!sg%!v8-U!v8?W!#YvA!td-V!tdUT!td'W!sg%!td-V!td?X!td>!wt2U!wt+U!wt+U!wt+U!wtZY!u'-!wt+!v%,X!v%UW!v%'Z!t-$!v%/Y!v%?[!v%?!tRRX!tR'[!tW$!tR/Z!tR?\!tR<!wS2Y!wS+Y!wS+Y!wS+Y!wSZ]!u%-!|I,!uoOZ!uo'!sq$\!uo/]!uo?_!uo=!sg+^!sg?`!sg:!vV2]!vV+]!vV+]!vV+]!vVZ!t%$_!tr$!vV/!u+$`!u+?c!u+I`!u++`!u++`!u++`O1O5f!sZ3a!sZ+a!sZ+a!sZ+a!u`%!#hH1!s_$!#yv%\Q1w!$Ce,2S23!x<&!sX/b!sX-!$D97!#O;%!sM-f!sM2g00kfS24g00m:S25!tp&bO1O1Q!s5%!sW&1S26!t'0Hg00nYS27g00o9S28!$#l$oYS29!sm/O2O1S2:g011:S2;!sA/S2<O2Q1HQ27Q!sf$Q!sa%!tA'O2S2=O1S2>Q!s_%!tZ,?O2S2@!t_&EQ1IQ!sr%EQ2>Q2:!#O6&!#G4Yfp+0!tv%c!#k-4!wo$d!vn$!w]=e!w]Ie!w]9Q24Q!wS+e!wS%!wD2!vR3!sO'!w5%AQ!w0+!s<$S2BO2Q!vO2B!vO,A!vO1!uH7f!uHIf!uHFf!uHKf!uH,C!uH,!s<$S2D!uH5D!uH,C!xo`jp+01hp+01g!xo5!v,$h!v,Ii!v,Fi!v,Ki!v,,E!v,,!s<$S2F!v,5F!v,,E!xM>!tw$j!twFj!twKj!tw,G!tw,!s<$S2H!tw5H!tw,G!w|^np+01lp+01k!w|5!u\$l!u\Fm!u\Km!u\,I!u\,!s<$S2J!u\5J!u\,I!wS2!tN/n!tNKn!tN,K!tN,!s<$S2L!tN5L!tN,K!w&[22p+020p+01o!w&'!u3-20!u3J21!u3,M!u3+!s<%S2N!u35N!u3,M!{-4!t/72!t/,O!t/,!s<$S2P!t/5P!t/,O!v:Z6p+024p+023!z>/!tl74!tl'!ti,!s9&!tf3!sE'5!sE&!tr&!sx4!sF&!s&$2!sf66!sfB6!sf,!uqV:p+028p+027!uq%!tK18!tKB9!tK,g012]!tMC5flushp,2ra!tZ2,2HHO<!uv$NQ1E!s?&sp!tK$!s0$g0146S2QQ1wQ1Q!$k53!#~T$2RO!zJ&SO1S2TO2S2UO2O2S2V!t'+Q1Ip,1SO2S2W!s5$!$U~%!$j]-!$j`-2!$lD0!t8&XO1S2YO1S2Z!tB%!s$/S2[O2Q2UO2S2\O2S2]!tL%g014SS2^Q1I!#{q'!v~%1H!#|&+23O2S2_Q!u1'`!u1/!#s}'!s^,v!s^0a!s^+b!s^1y!s^3!#mc'!#F7$!#6]'2S2cO2S2d!sp+e!sp1m!sp'S2f!ss'!s:&Q1_O2S2g!us&hO2S2i!sd1{!tV3!s7&!wH32RO1S2jO1S2k!vu'lO2S2m!tf+n!t$/g014oS2o!z0$!t--!s8+Q2@O2S2p!se+q!sb/6;S2r!sb,2^!sb$!s8'!#:-%26O2S2sO2S2t!sm+uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|!~;%2VQ2|!}^V?p+02=p+02<!}^$!sn&NQ2]Q2{!swVCp+02Ap+02@!sw%!sn%NQ2`Q2z!swVGp+02Ep+02D!sw%!sn%NQ2bQ2y!swVKp+02Ip+02H!sw%!sn%NQ2eQ2x!swVOp+02Mp+02L!sw%!sn%NQ2iQ2w!swVSp+02Qp+02P!sw%!sn%NQ2nQ2v!swVWp+02Up+02T!sw%!sn%NQ2qQ2u!swV[p+02Yp+02X!sw%qQ2ug017F!#7Pg!#6H$2FR!#7L&FRp!$~P$2}O2g018X!su&3HWF!#:}+!$29&!$o:'!||%!$yL'!#83+6O1S2~O2S30O2S3!#9^$9nS32!u7aQ1q!$3`&g01;CS33g01;nS34!sA-!tf&I!u$'O2S35g01<FS36g01<kS37Q1=Q34Q27Q2^g01=JS38!sj$Ig01=lS39Q1=Q1IO2S3:!$4}+!uz&!sD&!t-,;O<g01>FS3<!#<\2]!#<\$S3=O1S3>!#6M%27Q3=!s>%?Q3<Q2!sD$@!sD'>O2S3Ag01>kS3BQ1wQ2TO2S3C!uQ'wO2S3D!sU'T!uj+2UO2!#YV'000S3E!#7g&!sY$Fg01?SS3Gg01?oS3H!t&%f1O3pB0000i212HapB0121S3IQ3FQ3G!t6'!t'/!sF$JQ!tl&!x\$KQ!ta,~!ta+30!ta3L!s|&!tL&~!tL,!tF'M!tF0!sh0!sF$NQ1Cg01@SS3O!x{$A?S3PQ!s3'_S3QQ1=!s3$B=S3R!s3+[S3Sg01C?S3T!s;'CjS3Ug01DIS3VQ3Vg01DiS3Wg01EIS3XQ1=g01F4S3Y!y',Zg01FWS3[Q!s<&!x{,\O4g01G>S3]O7g01G^Q!t;&Q3WO2S3^g01H@f0f2Q39g01I2S3_g01IRS3`O2Q1KQ!s6$J2f0f2O2Q3`O3dg01J^!tO%f1O3O4S3ai224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q35f0i257__arith!s<$5i266__sat4!s6$6i27!s6%5!s6$7i28!s6%6!s6$8i29!s6%7!s6$9i2:5cstr0!s5$:i2;4cstr!s4$;O4Q33Q34!|R,p!s%7xO1S3bO1S3cO1S3dO1S3eO1S3fO1S3gO1S3h!yh&!#46&!#D|$4O1S3iO1S3jO2S3kQ36Q!~=1Q38!}w5;Q3hQ3j!~$&!sb%lO<Q3>Q3?Q3@Q3AQ3CQ3EQ3IQ3JQ3KQ3LQ3MQ!z9$!z#$Q!z/&Q!z&&Q!y}&Q3S!x^,UQ!yi$Q3WQ!y_$Q3\Q!yJ+!tE%mO4Q3]O7Q3^Q3a!x8%!x+%!w{'kf!vy%!wV%!wL%!wB%8!wH%!w?%!w7'O@g01K=S3ng01LJS3oQ1AQ1qg01Lf!#6P$1S!#6]&!#6},O6S3pQ!%8g&Q1IQ1IO4S3qO4S3rQ!sm&!vh&3pQ3qO4O2Q!#7|f3d!y<'qQ3d!#7h-2XO1S3sO2S3t!xJ:qQ1IQ3:!sk$s!x@'!sX$uO<Q!#784^!#78&vO1S3w!#78,v!s>%x!xo~Q3Z!xo-!tt$y!xoDt!xoQ!vj&3dQ!|C'3s!z'&z!vb9!vY&u!{|'!{q$wQ!v$~1=Q3y!v$$!{fEz!{fSQ3nQ!zp+3d!zk,g01N@S3{!$mXEp+02`p+02_O;S3|Q1!%5ZRp+02b!sl$!#i=$2_!#ng&!s0%c!s0+d!s0&O?S3}!t7$!#Wr$e!sH+!%3C8!sE+!%3F5!sB+!%3I0S3~O2Q3{!$l/1!uc%!uG'!sa$!$l5+!sC,!s?$4S40!sB$i!t2+N!$@<'2`!$\HG!ug'2S41O7S4!#dV4!sI/3Q1_O3S4!${52!t>$O3S4!#r?$k!tw+Q1lO3S46!s=-!$Y/0S47!#tS42b!#tS9S48O2S49O2S4:O2S4;O2S4<O2S4=O2S4>!yo%[Q1@Q1A!#6@'p+02^p+02]O4Q1DO3S4?p+02a!w45p+02Jp+02[!sa$!#YC%Sf0!}u$f0!#X<%g01P7S4@O2S4AO2!tE$QJS4B!tH6!zz&!tH%f!vf$C!#5c5!#s=%S4DO1!#5`+4DO1O2!~[Ap-0p-0!t?%!s%4@Q3Og01RXS4Eg01SDS4F!#A~$SmS4GQ1=Q3fO2S4HQ!s?$Q!s:&cO2S4I!s:1bO2S4J!s4&1qO2S4KO3O3O3g01TVS4LO2!t@%Q4E!sa1eO2S4M!s:1dO2S4N!s:'J!sC01xO2S4O!s4'!#Jo&S4P!t?%O3Q!t<%!#5N$O3O3S4QQ!#EQ+UBS4R!sv$!s+-!#5l%f4!s6%g01U`S4SQ1=f6O2S4Tf7!sJ'O4O4f2!s4,f1!sp85!s627Q!su%7O2S4UO4S4VO4f3!s|/Q!#G++V>S4W!#7?6g01VbS4X!sB:WFS4Y!#7w8!#86=g01WjS4Z!vp$!#a&%2S4[g01XMS4\Q!sA+2j!sA%]!#8`'!#95>4]Q3[g01Y4S4^!s7$[!sq'4O2S4!~E$`!sq&O7g01Y!uk8O5S4aO7S4bQ1LQ3VO1Q!v<9Q!usV!t`'!#^Y$XO1S4c!u[%dQ4\Q!uaOQ!u\&d!#>{%2[O2S4eO3S4f!u\+!u9DX!u9V^!x4%Z;S4g!uJ-3O2S4h!uX-!xH&iO3S4jQ!s-%k!u]$d!u]If!sS$j!uDM!wWV3ZQ!z2+2XO2S4l!t>&S4mg01Z^S4n!sf7f9O6S4o!tdE!uZA`!tM$!vf%hQ4lO3!tM+p!t$aj!t$$[!su+q!su,!uG9:O6S4rO8O8O8S4s!s/%!#Be:i2<4__x1pB012<i2=4__x2!s4$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__x5!s4$@i2A4__x6!s4$Ai2B4__x7!s4$Bi2C4__p!t0%Ci2D4__p!t0%D!#9c=g01[BS4t!#;}$f2f6!#;{$6Q1Hf2f!zd$u!#;s%[\S4vO2S4w!sT&6!#61$xQ2^f7Q1Hf6!|f&yO2O2Q4t!#id&F!sq'z!s,%{!s_%|!sF%f7!s]$Q4z!#ro/!sJ%}f:!#iL&!t>'~Q1Ff4f8O2O2S5!#qx$Ff5f6O2!sG$51f>!#Y&-!#Y0%52!s;5pB112<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$Df0Q4vQ2}f9!#Os%!#F-$gp+02h!#q~'f7f8f;f=p+02cp+02dO?!#HX$i2E7__sat0!#H]$Ei2F!s7&!#Hh$Fi2G!s7&!#Hs$Gi2H!s7&!#H~$H!#I+-i2I3Hin!x[$IQ1JQ4CO1ei2J2Hx!s;$J!s+$0g01\9S53Q4?p,1SQ4@O3e!#@e5_!#@e%54O1S55!#@h+54!s>%6!#@kC!yt$!#LN1!#<T$!sg$7!#LS'!#4Kth!}z'58!}r;3O6S59!#4;,5!}r>!}j%!|f%S5:!uS'!zd'0O2f!#q/&If1!#_S/!yp%CS5;f0Q2\p,1SfTO!s~%!#NNGS5<Q55Q!w79B!#gY&7O1S5=O2S5>!#a{+5=!#c^+QQ1w!s7$S5?!#b-15@!#b-/5=!#b-35A!#b-/!sh0!sF$B!xjF!x`\59!#<NEQ4hQ4eO3S5CQ4\g01]IS5D!y&$!#b>$wO2S5EQ11Q2SO1O3S5F!#;n4!t6@!t$$Q!s{%5EQ18O3S5G!sk'!ySH!yP+f!#JK$Hf0Q!#{{'!#5;'1!#6B$5H!w03!yc&f0Q2W!y`$V!y`Ci2K!#bJ$!s6%Ki2L!s6%!yz%L!z$1IQ1EQ4A!tE$eO;Q3{Q40Q4>g01]lQ!#N<3!#N8&F!#N8'!#M`7!sJ$^!#O&&5Jf0O2S5K!#3|5a!#3|&LO1S5M!#3|,L!s>%N!#3|H!#Mf8!#LL,!#LA'!#L6'I!#L?,PO3S5O!#Kv/!sf2H!sf4OQ4KO3S5P!#LS7!#5W+!#LK-SQ1=f4O2S5Qf2Q4TO4S5R!#Kx+!sE$5O2S5Sf3Q4U!#KL-!#EvQ!#HHWlQ4\Q4i!#EQHi!#H0,l!#FR&SO2S5TO3S5U!|z,4a!#H5}!#DH&[Q4_O3S5V!s-$!#8c/!~CHV!#Gj~!#Gj0RO2S5W!tk'!#GGc5U!#GG,[Q5W!#GG'!s}aV!s}$l!sr2g01_L!z1m!#7p&!#rr+!$3\1SO1S5XO1S5Y!$3<'5ZO2!xR&!zkV!t;/!%x~-!%z402YO1S5[O!$4b45\O2!w%+O7O6!#I}$O!#?5H=!s+$>!s+$?!s+$@!s+$A!s+$B!#9+0!s%4!#I''4f!#}M$f1Q1Hf4f!$r3&4v!#HS13!#3v$]f4!#@B+5HQ5]!#HF08O2f9!#:-'7f8O2S5^!#H2$9!#:H'F!#H]%5_f8!sd,Hf5Q5ZO!#Jf05Q!vF$!tb%!#HS7!#Heaf0Q2}!#HV'f!#H[$!#HV'8p,1Sf7f:f<p!#g}&cO=!#<&,E!s+$F!s+$G!s+$!#H-/!#Gj-Q5<Q5IO:Q40eQ3{!#fG,4=p+02BQ3{Q42Q4<g01`!x%$43!wx$!#fc&b!#fc;f0!#fb/`!#;=$`O7i2M1z!tN$Mp+02>!#k$$1]O6!s},a!#gb?41O7g01`LQ1PQ5J!u~+!s\A5`p+02\!ta$!xN%!sS&!#e2-!sh-\!sk,_O2S5a!xd'!#>X6!#?2$!#e:-5b!#>U5c!#>U&cO1S5d!#>U,!#[R$5e!#e@]=Q!#b_+Q!#bZ4!#a^08Q4UO4S5ff4!#bB,!#bNT8!#=t%!|f$gO4S5hO4S5if3!se'Tf8!#b\-!#>8E!#_e~UO2S5j!#_XY5jg01a_S5k!uy$\Q!s/%!#;E%YO2S5l!#7'&^O2S5mO3S5nO3!#6U,!#>owkQ4\Q5j!uGI!uA&Q5n!#9b%!#_Mc4mQ4r!sdF!#]mC!#]@D;O6S5o!#]@%5p!#:=ji2N4__x8!s4$N!#:K%B!#\^AQ!#:W-2f7!#3M$7Q!#\S$Q4vO2S5!$E:%!#9q&rQ2^f8!#[o$!#3i-\f6!yJ&sO!$Vc&!#;5$4{!s`%!#;B%f8Q1\f7!sS&u!#\Y/4}f;O2Q50Q51f?!#:%4S5v!#:>cN!#:D$!s+$!#\',!#67,!#y^&!#:b'hp+02i!#\:2>p+02dp+02eO@!#:^QIQ1JQ5bO1S5we!#:p03Q5J!t[,5a!#[\8`!#7/&xO1S5y!#7/,x!s>%z!$1q~3\Q4\Q3\!}f+!$$~91E!$4S/3O1O2!$%8NQ1EQ27!#tl'!sl-eQ5yQ!u[D5:Q!#[4$!%cz+fE!#[9N!t4<5>Q5@Q5AQ!#Yg8!#_V5!#PX,2O2f!w8+!#9FE!#4c9!#3g84O6!#IQI!#8K%iQ!#85${!#6L$!#Z'S!sv23\Q5{!#T%$\Q!#Z3P!#5:$!#H3-Nf!#Fx&0Q1\f1Q1^O2!#ZC4!#4702!sL&O2!#ZT8=!#E~+f!$I+,!y8+GO4!y8FK!s+$!#ZU/f0O?i2O5Hpend!s9$OQ3{Q44Q4;p+01]!s4$5Q4:g01bB!$++/!#Zk%+02:g01cUQ4?Q1[!s@1[Q1=Q5Kg01di!$1&=f1Q5MQ!#Z@E!s%/Q!#8o:1=!$#x81pQ3hO1S5|O2S5}!#Zn3IQ4OO3S5~!#Y}'S60!sq3!s^,!$$`$hO2!s7%g01f;!s-&d!t=$^O2Q4HO3!t77!$%{%!t8-1!t8&!s/,0!u=<5|O1O2S62!tZ1gO2Q!#\j$!sz&3!sz41!sz3!sj,J!uu$!sb+4!sY'4!sk<!sA,0!sJ=0!s/O4!s/X3!s/4!t:A!#_B+!s$_!#IoC4Uf9!#62+S65!#Io1!#`^49O2S66f5!sM-9!$,t/!t;75g!t517!s5/!#J3-!sL08!#aH~!#aH6!#J'$6O2S69!#{s/!s^B[!#J'+69!$--+15O1O2O3S6:O!#aU/S6;!#Ig|!tM%4cO2S6<!#IrM6<Q5nO3S6=!#IuR!ty]_!tnN4_!#og$6>!#Keh!#BjE5!#aE'5o!#dX~!#dX$12Q3i!#63$?!v6H6?!#aK/!#d0a6:Q!#e/+hQ6?!#e/h!$,M$69!sr&S6@!su,!}qP4q!}<Hh!|y-!~yn_!~n0S6A!t[G6>!t[E!#EF8<O6S6B!s[R=O6S6C!s[R>O6S6D!vJo6<!#6:S6=!vG-!tv9?O6S6EO7!s$-8!s$/!#h[iNi2P4__x9!s4$P!#Gb%B012Di2Q4__p!$44$Qi2R4__p!t-%Ri2S4__p!$44$S!#D4M!#V$'6f2!#V$$2Q4~!#iS81f2O2S6F!s,%Gf5!#H{'5Q5sO2Q6F!#Ux0!sG/!$3F5!#IS$f8O2f<!#j<-!%<'$f<!#k,$!sh&;!s=%Ff5f=!s='5_!s;$!u:'Q1F!#Ww$!#>c$HQ2^f9f7!tb+!u^$:f9!u^%9Q1Hf:!tf$!sH&fAQ4tfBQ4tfC!sW,;!st%I!sZ+;Q1\f<!#KU'O2fD!s0'O2O2!#kDI!#X2ZP!#X8-!s+$Q!s+$R!s+$Sf0!v,-!$za%f8!uh%8Q2mO!x&$J!sH&!$y{'f8O2S6K!sL&pO2!wn/y!sm4d!sm%L!sH'v!sH4a!sH%M!sH'u!sH4_!sH%NQ31!#mn1!#N}5p,1Sf8!#ZK-9f:f;!#n,/E!#OF,!#ZMAO!#_9$!#Z=%O6O6Q3{Q46Q49Q19!u&%!$QG%gMS6OQ18f0O2S6P!$1h$6P!%&~'l!xd&+02Yf1p+028f1f0!xx%!#[I,46e!t2$7Q48!t2+!#[Y+!t$-2g!sw24!sw97e!$U:$!sP-3!sP7!#iV$!s$,Q3|!tY$3}Q3~g01h7!$cg`!wI+!#R2$!$[TJ!$-n%Op!#Rb/iLp!$\fA!$-J+!#Rq~!t_$}Q5~!#OS'Q!#M4&!#N~4Q!#Ms3!#On=!#P:F!t:G!s/G!#P:j!t:A!#P:~!s+$67f4Q4U!#ri?!sP&6!#O@/!#P4-3Q!#O7H!#M2~!#IG+!#K7E5l!#r$/1TO2S6RQ5mO3O3S6S!#M=~!#M=0!u+O4l!#M=%T!#M=~!#M=/6R!#M=~!#M=,!#P=I_!#M,}4_O3S6U!#M0I!#L[~3[Q6U!#L[xl!#I7TT!tXD!#L=<!#Kz<!#K_p5!uNVS!uN,!#KD~!#KD&!s+$!#K</!s+$Q!s+$R!s+$!#J|W7!#J|+5!#l[$!#J|,6Gf6!#I^'6Q5u!#Ji5!sG&4y!#Jb89!#Jb+4}!t?%!#J[-<f=!#J[&8O!#J[+=!#J7'!#JK%!#J`$!%`@%!sA'!#Ip-!#JLC<!#J}/<Q1\f=!#JI~!#JIc!#J&$!#Iq&!%E/0!%M13h!#z?$!s&$!u~%6LQ6MQ!#I<$!#I7Bp,2FR!#I<n:!#Fe-Q19Q4BQ5J!#Gr$!wX'!#Ej$!#I9$1O2S6V!#H7%VQ1Hp!$sO+!xE&v!$v0/df2O!$v0&f0!sw,a!sw&2O2S6W!sw&W!sw&!$64%!x^%tf3Q5dQ!$5YEQ!#EfC!$L<+P!#p+%!$Ll8!$MB,!$L^H!$LD,5S!$pe8!#<<Q!#]6H!#e/+lO3S6X!#>j~!#=Z%5!#8w&!#[-:8O6!#=HbX!#=H/5T!#cOn!#?j+!sr+!#c5_k!w:+!#9Ak!$G6:NQ1Ef3!#8W+1H!$Fm$O!#7u,I!$gI&!#7_%5!#8G$F!$47$!#7_%]!s;%!sX%F!$Gu$S6Y!$FO-Q6Y!$H3&!#6Qc!$F:1!$2V$!~_&:O2!#4}-!$2\-;!#4w,!%1JB!#T^%f0O1Q4v!#442ff4!#44,n010!s#%i2T1H!s`$Tf0O1n20!sA'2110!s3&!#5y/!%K$gx!%:&+1xO2Q3D!%9oA1xQ1w!%J3&wO2S6ZO!$dc=!%9@p5E!#BM'!%6>:D!%95W1x!%95'1w!%95$6[!v$:!uw$6Z!%95-!uu~!uu%5E!%95H6[!%95_1x!%@z,!~E'!#`~+!$KL'!#<Q$Q5b!#;UI!$J0U5Q!#Uv-S6\!$IdA4Uf8Q5gO4!#~B$T!$I=~!$I=GRQ!%%t%6]Q4!$IBW6]!#V2%5EQ5WO3S6^O3S6_!#<HL!#U|[6!t|I6_!#Un:!$Fvl!s+$!$FnN!$FN$!$FE3wf6!#Fg'4tQ!$F'/Q1w!#mq&!#KW$!$E\rS6`!$E_-!&gi'e!$E_F:!$E_a!$EW9!%l:,3ei2U3A0!wi%U!%LUhb!%LU,b!#6Z%I!$a1&!%na$6aO2S6b!%LZBbQ6a!#9i%!sX%c!#9i~!#9i0!$S2$!tE%d!#6}Cb!%L'Xb!#9t'6a!#9t%e!%L'9!v&$6c!#9t~!#9t36d!#9tIe!%L'`b!#9t7v!#9t3a!#9t~!#9t+!#9_08!#9_-!#Mk,S6f!#i6,!$\E$!#9t~!#9tG5[O2S6g!#9oZgQ!#9a$h!#9a~!#9a&g!#9aHh!#9a~!#9a:Q!#7^0v!#7^~!#7^Jv!#7^0V3A0!u`%V!#7^hc!#7^,c!#7^+^O2S6i!#7QBcQ1^!#J<&!sX$j!#J<~!#J<1!#4ODi!#7FXc!#J<+^!#7F%!%eS9!uw%6j!#J<~!#J<4m!#7FIk!#7F`c!#7F7y!#7F3d!#7F}!#J#34Tf5Q5h!#xc$f!#6w~!#6wF2ZO2S6l!#6wZl!#Ih+!sv%3iO2!#xq$m!#72~!#72&!#xkH6m!#72~!#72I!&29'f!#72~!#72A!tS'2cO3ei2W3A0!$\H$W!#72he!#72,e!#Gj/SO1S6nO2S6o!#7:BeQ6n!#Ge&!sX$p!#Ge~!#Ge7!tE$q!#4NCo!#7EXe!#Ge+n!#7E%r!#7E9!v&$6p!#Ge~!#Ge4q!#7EIr!#7E`e!#7E7{!#7E3m!#7Ei!#7BE!#Gh/7Q4TO4f5Q!%`?<!#ZH~!#ZH=1T!#ZH$s!#7^Zs!%]>&l!$YZ$t!#7S~!#7S&s!#7SHt!#7S:!%XTB!#7SQ!#Z<E!%W1$!%W$0l!#Z2+!%V`-l!#Z',!%U`u!'+J-!#9+J?!}S-!#8~/i2X!%UD$1!}v%X!}^/!#97@!&DG&2lO3ei2Y3A!%Vc%Y!#97hg!#97,g!#97/5O1S6uO2S6v!#97BgQ6u!#97&!sX$w!#97~!#977!tE$x!#6@Cv!#97Xg!#97+u!#97%y!#979!v&$6w!#97~!#974x!#97Iy!#97`g!#976!&J>'!#98,t!#Yw~!#9054Q5f!$Cw9!%7--!sZ08!#9d$!%7@~!%7@RRQ5X!#9_$z!#9_Zz!#K-&k!#9_${!#9_~!#9_&z!#9_H{!#l{~!#l{_1Ef6!$Vl+!$]i&!#9g&5^!#lez!#9f,2s!|X,!#KpY!#K^$Xi2Z!#9d%1!s7$Zi2[!s7&!vt%[!~D/!#9u?!&UR+2sO3ei2\3A!%i9%\!#9vhf!#9v,f!#9v-2RO1S6|O2S6}!#9vBfQ6|!#9v&!sX$~!#9v~!#9v7|O2S70!#7#C}!#9vXf!#9v+|!#9v$71!#9v9!v&$6~!#9v~!#9v370!#9vH71!#9v`f!#9v7o!#9v4p!#9vl1!#lrF!#\X'9Q5g!%#KA!#9v&!%Je29Q66!$$+&!s?$65!sn1!#:;~!#:;D5YO2S72!#:6Y72!#:?&?!#;3+!$y7$O3O3S7!%J<~!%J<&72!u-H7!%J1l!$VaG!%J1N6BO!$O/~!$O/+!$NlL2!#<#,!%Il+!sC&8!$LP/!#<I&!$Nj-!%]0+9Q5^O!%IB1<!%IB'@!$=1=!#<z`P!#=$:!$LJ+?Q2>!#='MA!#5;,!#ai-!#O^$Z!#5;-!#<m@!&k}-3ei2]3A!&#9%]p+02WOOp+02NO4O4i2^3A0!tB%^i2_3A0!#>=$_i2`4Wlbs!s4$`i2a3HK!#QU$ai2b3HI!xn%bi2c4HOUT!s4$c!$m3$!$>e,12!s/&!sF$Ti2d5Hstrm!s5$d!sU+1!sU;e3HP!z-%e!sSEf3HH!$VL$f!sSEg3HPV!s3$g!sSEh2HW!s2$h!sREi2HS!s2$i!sREj3Hsp!s3$j!sS?2!sS$k3Hol!sS$ki2l3Hao!s3$l!w;Em4Eout!s4$m!sTEn3E!&+v%n!u8Eo2Lh!s2$o!sREp2L!uc%p!sREq2Lw!s2$q!v7Er2H!#40$ri2s3HG!$\4$si2t2MF!s2$t!t?Eu3HAG!s3$u!sSEv3HR!z$%v!sSEw3HR!tn%w!sSC!wcEx2Z!xe%x!sREy2Zi!s2$y!sREz2Zs!s2$z!sRE{2C!xb%{!usE|2C!xb%|!sRE}2C!xb%}!xbE~3_H!%,~$~i304Epb!|%$30!t5D313_H2!sS$1!sSE23_H1!sS$2!sSE33_H!s3$33!sSE42_H!sR$!$|k%n21!ud;354HGR!t$%5i362MP!s2$6!t4E72MS!sR$7!sRE84Hag!|?$38!sTC!s+$O!szE95Hlen!yq$39!sUE:3Har!sS$:!sSE;3Hsc!sS$;!vaE<3HS!yG$3<i3=2HR!s2$=!{TD3>2HB!sR$>!t3+0!t3;?3Hg!u5%?i3@2Hn!s2$@i3A3Ha!y]%Ai3B3Ha!x;%Bi3C3Hag!s3$Ci3D3HDI!s3$Di3E1!se%Ei3F1a!s1$Fi3G1X!s1$Gi3H2m'!s2$Hi3I1m!s1$Ii3J2m!t9%Jo").
Qed.

(* DI only sees a memory pointwise *)
Lemma DI_ptw : forall m1 m m' X, DI m1 m X -> (forall x, m' x = m x) -> DI m1 m' X.
Proof using HWF.
  intros m1 m m' X HDI E. clear HK32 HFR0 MEMCPY.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  apply (DI_agree_frame m1 m m' X (sp - K) 0 HDI); [intros x _; apply E | lia | lia | lia | intros x Hx; rewrite E; exact Hx].
Qed.

(* aw_finish with P's store order: block_start first, then next_out, avail_out, total_out *)
Lemma aw_finishP : forall m1 m X (n : nat) (vtot : Z),
  DI m1 m X ->
  let len := Z.of_nat n in
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let M0 := wbytes m (zw (OUTB + olen)) (fbytes (arr_get (ds_window X)) (ds_block_start X) n) in
  let M1 := wbytes M0 (zw (S + 152)) (Z_to_le_bytes 8 (ds_block_start X + len)) in
  let M2 := wbytes M1 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len)) in
  let M3 := wbytes M2 (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)) in
  let M4 := wbytes M3 (zw (strm + 40)) (Z_to_le_bytes 8 vtot) in
  0 <= len -> len <= cs_avail_out (ds_strm X) -> 0 <= ds_block_start X -> ds_block_start X + len <= 2 * ws ->
  0 <= cs_total_out (ds_strm X) -> vtot mod 2 ^ 64 = (cs_total_out (ds_strm X) + len) mod 2 ^ 64 ->
  DI m1 M4 (awpost X len).
Proof using HWF.
  intros m1 m X n vtot HDI len olen M0 M1 M2 M3 M4 Hlen0 Hla Hbs0 Hbs1 Htot Evt. clear HK32 HFR0.
  pose proof (aw_finish m1 m X n vtot HDI) as HA. cbv zeta in HA. specialize (HA Hlen0 Hla Hbs0 Hbs1 Htot Evt).
  apply (DI_ptw m1 _ _ _ HA).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apartF 1%nat 6%nat A16.
  assert (US : bv_unsigned (zw (S + 152)) = S + 152) by (apply u_zw_small; lia).
  assert (U24 : bv_unsigned (zw (strm + 24)) = strm + 24) by (apply u_zw_small; lia).
  assert (U32 : bv_unsigned (zw (strm + 32)) = strm + 32) by (apply u_zw_small; lia).
  assert (U40 : bv_unsigned (zw (strm + 40)) = strm + 40) by (apply u_zw_small; lia).
  intros x. subst M4 M3 M2 M1.
  set (bS := Z_to_le_bytes 8 (ds_block_start X + len)).
  set (b24 := Z_to_le_bytes 8 (OUTB + olen + len)).
  set (b32 := Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)).
  set (b40 := Z_to_le_bytes 8 vtot).
  assert (LS : length bS = 8%nat) by (apply length_Z_to_le_bytes).
  assert (L24 : length b24 = 8%nat) by (apply length_Z_to_le_bytes).
  assert (L32 : length b32 = 4%nat) by (apply length_Z_to_le_bytes).
  assert (L40 : length b40 = 8%nat) by (apply length_Z_to_le_bytes).
  (* move the block_start write past next_out, avail_out, total_out *)
  rewrite (wbytes_ext b40 _ (wbytes (wbytes (wbytes M0 (zw (strm + 24)) b24) (zw (S + 152)) bS) (zw (strm + 32)) b32));
    [| intros y; apply wbytes_ext; intros y'; apply wbytes_swap; rewrite ?US, ?U24, ?LS, ?L24; cbn; lia].
  rewrite (wbytes_ext b40 _ (wbytes (wbytes (wbytes M0 (zw (strm + 24)) b24) (zw (strm + 32)) b32) (zw (S + 152)) bS));
    [| intros y; apply wbytes_swap; rewrite ?US, ?U32, ?LS, ?L32; cbn; lia].
  apply wbytes_swap; rewrite ?US, ?U40, ?LS, ?L40; cbn; lia.
Qed.

Lemma emit_finish : forall m1 m X (src : arr) (so : Z) (n : nat) (vtot : Z),
  DI m1 m X ->
  let len := Z.of_nat n in
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let l := arr_slice src so len in
  cells DPImg.psegs m (OUTB + olen) 1 1 len (fun i => bnth (fbytes (arr_get src) so n) (Z.to_nat i)) ->
  let M1 := wbytes m (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len)) in
  let M2 := wbytes M1 (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)) in
  let M3 := wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 vtot) in
  0 < len -> len <= cs_avail_out (ds_strm X) -> 0 <= so ->
  0 <= cs_total_out (ds_strm X) -> vtot mod 2 ^ 64 = (cs_total_out (ds_strm X) + len) mod 2 ^ 64 ->
  DI m1 M3 (set_strm X (cset_total_out (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len))
                                       (wrap64 (cs_total_out (ds_strm X) + len)))).
Proof using HWF.
  intros m1 m X src so n vtot HDI len olen l Cnew0 M1 M2 M3 Hlen0 Hla Hso Htot Evt.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw0 & Cp0 & Ch0 & Zs & Zi0 & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  assert (Hl : Z.of_nat (length l) = len) by (subst l; unfold arr_slice; rewrite arr_slice_nat_length; lia).
  set (st' := cs_emit (ds_strm X) l).
  assert (Eol' : Z.of_nat (length (cs_out_rev st')) = olen + len).
  { subst st' olen. unfold cs_emit. dsred. rewrite List.rev_append_rev, length_app, length_rev. lia. }
  assert (HM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.RZmisc m1 m st') by (eapply DeflKit6p.RZmisc_mono; [exact HM | lia]).
  pose proof HM0 as (_ & _ & _ & _ & HGR0). mappedF 6%nat M6'. mappedF 7%nat M7.
  pose proof (zsl_upd_next_out_emit DPImg.psegs m strm zp S (ds_strm X) l Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs1.
  rewrite Hl in Zs1. fold olen in Zs1. change (wbytes m (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len))) with M1 in Zs1.
  assert (HB1 : BRm M1 X) by (apply (DeflKit6p.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | lia | cbn; lia]).
  assert (HM1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.RZmisc m1 M1 st').
  { apply (DeflKit6p.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM0 | lia | cbn; lia | intros x Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.in_GDo; cbn in Hx; lia | lia | intros x Hx; apply HGR0; apply M6'; cbn in Hx; lia]. }
  pose proof (zsl_upd_avail_out DPImg.psegs M1 strm zp S (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len) Zs1 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs2.
  change (wbytes M1 _ _) with M2 in Zs2.
  assert (HB2 : BRm M2 X) by (apply (DeflKit6p.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB1 | lia | cbn; lia]).
  assert (HM2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.RZmisc m1 M2 st').
  { apply (DeflKit6p.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM1 | lia | cbn; lia | intros x Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.in_GDo; cbn in Hx; lia | lia | intros x Hx; apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  assert (EM3 : M3 = wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (wrap64 (cs_total_out (ds_strm X) + len)))).
  { subst M3. f_equal. apply Z_to_le_bytes_mod_eq. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64).
    rewrite Evt, wrap64_mod, Z.mod_mod by lia. reflexivity. }
  pose proof (zsl_upd_total_out DPImg.psegs M2 strm zp S (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)) Zs2 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs3.
  rewrite <- EM3 in Zs3.
  assert (HB3 : BRm M3 X) by (apply (DeflKit6p.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB2 | lia | cbn; lia]).
  assert (HM3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.RZmisc m1 M3 st').
  { apply (DeflKit6p.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM2 | lia | cbn; lia | intros x Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.in_GDo; cbn in Hx; lia | lia | intros x Hx; do 2 apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  assert (OTH : forall P nn (f : Z -> Z) (w : nat), Z.of_nat w <= Z.of_nat w ->
            (P = W /\ nn = 2 * ws /\ (w = 1)%nat) \/ (P = PV /\ nn = ws /\ (w = 2)%nat) \/ (P = HD /\ nn = hs /\ (w = 2)%nat) \/ (P = INP /\ nn = ILEN /\ (w = 1)%nat) ->
            cells DPImg.psegs m P (Z.of_nat w) w nn f -> cells DPImg.psegs M3 P (Z.of_nat w) w nn f).
  { intros P nn f w _ HP Hc. pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs.
    apartF 2%nat 6%nat Ap26. apartF 3%nat 6%nat Ap36. apartF 4%nat 6%nat Ap46. apartF 6%nat 8%nat Ap68.
    destruct HP as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]]; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *;
      (do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]); exact Hc). }
  pose proof Cw0 as Cw0'. pose proof Cp0 as Cp0'. pose proof Ch0 as Ch0'. pose proof Zi0 as Zi0'.
  rewrite Lw in Cw0'. rewrite Lp in Cp0'. rewrite Lh in Ch0'. unfold zsl_input in Zi0'. rewrite Ein in Zi0'.
  pose proof (OTH W (2 * ws) _ 1%nat ltac:(lia) ltac:(left; auto) Cw0') as Cw3.
  pose proof (OTH PV ws _ 2%nat ltac:(lia) ltac:(right; left; auto) Cp0') as Cp3.
  pose proof (OTH HD hs _ 2%nat ltac:(lia) ltac:(right; right; left; auto) Ch0') as Ch3.
  pose proof (OTH INP ILEN _ 1%nat ltac:(lia) ltac:(right; right; right; auto) Zi0') as Zi3.
  assert (Zo3 : cells DPImg.psegs M3 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
  { assert (Zo0' : cells DPImg.psegs m OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
    { intros i Hi. rewrite DeflKit6p.cs_output_emit. cbn beta.
      destruct (Z_lt_le_dec i olen) as [Hlo|Hhi].
      - rewrite app_nth1 by (rewrite DeflKit6p.length_cs_output; lia). apply Zo. lia.
      - rewrite app_nth2 by (rewrite DeflKit6p.length_cs_output; lia). rewrite DeflKit6p.length_cs_output.
        specialize (Cnew0 (i - olen) ltac:(lia)).
        cbn beta in Cnew0. rewrite DeflKit6p.fbytes_nth_mod in Cnew0 by lia.
        replace (Z.of_nat (Z.to_nat (i - olen))) with (i - olen) in Cnew0 by lia.
        replace (OUTB + olen + 1 * (i - olen)) with (OUTB + 1 * i) in Cnew0 by lia.
        replace (Z.to_nat i - length (cs_out_rev (ds_strm X)))%nat with (Z.to_nat (i - olen)) by lia.
        subst l. unfold arr_slice. rewrite arr_slice_nat_nth by lia.
        replace (so + Z.of_nat (Z.to_nat (i - olen))) with (so + (i - olen)) by lia.
        apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cell_mod DPImg.psegs _ _ _ _)). change (2 ^ (8 * Z.of_nat 1)) with (2 ^ 8). exact Cnew0. }
    apartF 6%nat 7%nat Ap67.
    do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]). exact Zo0'. }
  subst st'. split; [exact HB3|]. split; [| dsred; exact HS3]. dsred. unfold RZ, DeflKit6p.RZ.
  rewrite Lw, Lp, Lh. split; [exact Cw3|]. split; [exact Cp3|]. split; [exact Ch3|]. split; [exact Zs3|].
  split; [unfold zsl_input; dsred; unfold cs_emit; dsred; rewrite Ein; exact Zi3|].
  split; [unfold zsl_outA; dsred; replace (Z.of_nat (length (cs_out_rev (cs_emit (ds_strm X) l)))) with (olen + len)
            by (unfold cs_emit; dsred; rewrite List.rev_append_rev, length_app, length_rev; lia); exact Zo3|].
  split; [eapply DeflKit6p.RZmisc_eqo; [exact HM3 | dsred; reflexivity]|].
  unfold CST, DeflKit6p.CST. dsred. unfold cs_emit; dsred. rewrite List.rev_append_rev, length_app, length_rev.
  repeat split; try assumption; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* memcpy into the window (deflate_stored's used / slide copies): any source the caller reads, any new window that
   agrees with the copied bytes on [off, off + n) and with the old window elsewhere *)
(* ------------------------------------------------------------------ *)

Lemma DI_st_win_f : forall m1 m X off (f : Z -> Z) a n (w' : arr),
  DI m1 m X -> 0 <= off -> 0 <= n -> off + n <= 2 * ws ->
  (forall j, a <= j < a + n -> 0 <= f j < 256) ->
  arr_len w' = arr_len (ds_window X) ->
  (forall i, 0 <= i < 2 * ws -> arr_get w' i = if (off <=? i) && (i <? off + n) then f (a + (i - off)) else arr_get (ds_window X) i) ->
  DI m1 (wbytes m (zw (W + off)) (fbytes f a (Z.to_nat n))) (set_window X w').
Proof using HWF.
  ltac2:(KReplay.run1z (kr_t_DeflStoredCall6p ()) [] "#/c=p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15!sY%;O1S1<pB1!t=$=Q1=g002]g004CS1>Q!s%$!sE%!s2%g00kfS1?g004aS1@p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kp,2FRf7f6f5O<g009=S1Ag00:SS1Bf5O2S1CQ1AQ1Bf3O2S1DQ!sE%6S1Ef7f4O2g00AGS1Fg00?5S1G!uw$!uo&Hg00JRS1I!tC$O1O2S1JO2!t}%<FS1KQ1Af7f0O2g014SS1Lf0Q!t$$6O2O2O2Q!sI$Q1Bf9f1O1O2Q1L!s1%Q!t9&2Q18!t<%MO1O2O2!v4%i201jpB1120g00;JS1N!tE%\\S1OQ1>f5O2Q!s0$g00DXS1Pf:!sg$3!vo$!tE'0O2S1QQ!tg%JO2O2S1RQ!ss'Y_S1SQ1>f8f1O3g01I2S1T!sB$1j_S1Ug01k=S1Vf<f1!u[$kZS1Wf1Q1Ef<f9!u[%f;Q1Ef:g009YS1Xf1f<!s?$1Q!t'$Q1Pf=O1f1O3n010!s#$20000O3!ub'11i!ub$1f6Q!xjR>f=f<O<Q1Kg00<aS1Yg00=hS1Z!w$-2g00?SS1[!s4$!s++!s%2!{f+[!xp+\O1S1]O1!s$/S1^!s71O1S1_!t</!st-[Q1^O1S1`!sW3a!sW7[Q!sO5bg00@8!u~>O6S1c!vL1Q!{6$AdS1d!zy&!t<$!~#$eO2S1ff>f=O;!vT%CIS1g!w;P?f!xD'g00F8S1h!s2&GVS1i!s2&I4S1jf=O1O?!zN$N!xz$If=O1Q!|a,3!sB+g00L2S1k!sG%k!sG-!s`%d!s?%!uH'O3!|q'!yGQ@g01l7S1lf?g01m?S1mQ1Eg00^4S1np,1pO1f=O2O1g01nIS1of<f;g01oWS1p!|s$3O3g0207S1qf>!{l$<f0Q1YQ1ZQ1_Q1aQ1bQ!wZ5ff@f?!w;$Q!w6RBfAQ1Pf@O1Q1h!s,%i!s,%jf@!w#4@!w#:Q1k!sB%!vz7@!vz9!tyTCfBQ1PfA!ty%!s,$i!s,%jfA!ty4A!ty>A!ty;A!ty5!xsSDQ1lfCQ!xi$Q!xd+A!#4c$of@f?Q1pf>!xZ%Q1qfB!y%$!xU$!v-QEfDQ1PfC!v-%!s,$i!s,%jfC!v-4D!v->D!v-;D!v-5f1!tvSGfFQ1PfE!tv%!s,$i!s,%jfE!tv&g00WXS1rQ1ZfG!vU+Q1GQ13!~Q$XaS1sg00Y@S1tO1!#:>$Q1PfF!#;B$S!s5/O7!uU$!st%g00_BS1u!sy'HQ1s!s%$t!#5\$v!sr'h!sr1h!sr9`NS1w!sr-!se+i!se1i!se-g00aZS1x!sj'bkS1y!sj%!vT&1SQ1j!sX$6!sV%d7S1z!sV$!sH$!sD'4!sD%eFS1{!sA23!sA%f^S1|!wfPHfG!sj'<g00h1S1}!sN$!vn&!v%&!uI&!sQ'5!}~%!#6$XIQ1lfH!|33F!|3'!{@$p!{'$!|3&GfB!|3'!wP$I!y:4!xA'!y0,H!y01H!x<3JQ!y'0!xv-I!xv1I!s`6!xq:!s`0i!s`0x!s`&!xg7I!xg&Q!xb%J!xG+I!xb&Q1{!s<2!}x%!xXQKfJ!se'<Q!xS-I!xS%!s,$!u'$!sL'!xS2!uv'K!vX<J!vX1J!vX3K!vX<!s`0i!s`0x!s`&!vX7J!vX1K!vB+J!vX-!s<1!vXWLfK!se'!vX0J!vX%!s,$!u'$!sL'5!|']MQ1lfL!|'3J!|''IfHQ1pfG!|',K!|H$!|',M!we<L!we1L!we3N!we<M!we1M!we3N!we9M!we1N!wO+M!we-!s<1!weWOfN!se'!we0M!we%!s,$!u'$!sL'5!{=7O!ut<N!ut1N!ut3O!ut9N!ut1O!u^+N!ut-!s<1!utWPfO!se'!ut0N!ut%!s,$!u'$!sL'5!zY[QQ1lfP!zY3N!zY'MfLQ1pfK!zY,O!zv$!zY,Q!w%<P!w%1P!w%3R!w%9Q!w%1R!vk+Q!w%-!s<1!w%WSfR!se'!w%0Q!w%%!s,$i!s,%!sL%5!yu0!u8$S!u89R!u81S!tz+R!u8-!s<1!u8WTf!t<+!u80R!u8%!s,$i!s,%!sL%5!y9YUQ1lfT!y93R!y9'QfPQ1pfO!y9,S!yV$!y9$!vE$U!vE9T!vE1V!v/+U!vE-!s<1!vEWWfV!se'!vE0U!vE%!s,$i!s,%!sL%5!xU-!th$W!tR+V!th-!s<1!thWXfW!se'!th0V!th%!s,$i!s,%!sL%5!x,WYQ1lfX!x,3V!x,'UfTQ1pfS!x,,W!xJ$!x,$!uu$Y!u_+X!uu-Z!s<+Y!uuZ[fZ!se'!uu0Y!uu%!s,$i!s,%!sL%5!w]+{f[!tM+Z!tMZ\f[!se'!tM0Z!tM%!s,$i!s,%!sL%5!wBU]Q1lf\!wB3Z!wB'YfXQ1pfW!wB,[!w_$!wB${f]!uZ+\!uZZ_f^Q1jf]!uZ3]!uZ%!s,$i!s,%!sL%5!w#&!t5Q`f_Q1jf^!t53^!t5%!s,$i!s,%!sL%5!vgSaQ1lf`!vg3^!vg']f\Q1pf[!vg,_!w+$!vg$!uBQbfaQ1jf`!uB3a!uB%!s,$i!s,%jfaO1O5f0!sN/b!sN%!s,$i!s,%jfb!uj%!#TO'!#L?&c!#;i$JO3!sC4h!sC'!#U87!#<R&!sJ&k!sJ4?g00m:S1~Q1j!sL$1Q!s2$!sO'1S20!sx0Eg00nYS21g00o9S2!#i0%oYS23!sj+O2O1S24g011:S25!s>+S26O2Q1EQ21Q!s`$Q!s[$!t;+O2S27O1S28Q!s\$!tT-9O2S2:!tY&AQ1BQ!sr%AQ28Q24O!#Ku/!yKQfQ1lfe!yK3c!yK'!xX$p!xX$!yK&df_!yK'!wn1e!wn?f!wnFf!wn<!w]%!sG$1Q!wZ3!vn2!sL%!wK%;!vh%!s9%S2<O2Q!ve2<!ve,;!ve1!u94g!u9Fg!u9Cg!u9Hg!u9,=!u9&!s9$S2>!u95>!u9,=!xv]jQ1lfi!xv3g!xv'ffeQ1pfd!xv,h!y;$!xv4hfi!vFFj!vFCj!vFHj!vF,?!vF&!s9$S2@!vF5@!vF,?!xW>ifk!tkCk!tkHk!tk,A!tk&!s9$S2B!tk5B!tk,A!x1[nQ1lfm!x13k!x1'jfiQ1pfh!x1,l!xN$!x14ifm!uxCn!uxHn!ux,C!ux&!s9$S2D!ux5D!ux,C!wc3!tE'o!tEHo!tE,E!tE&!s9$S2F!tE5F!tE,E!w=YrQ1lfq!w=3o!w='nfmQ1pfl!w=,p!wZ$!w='!uR'q!uRHr!uR,G!uR&!s9$S2H!uR5H!uR,G!{T4!t%4s!t%,I!t%&!#9u%J!t%5J!t%,I!vSWvQ1lfu!vS3s!vS'rfqQ1pfp!vS,t!vp$!zj-!u64u!u6'!u3&!s6&!u03!sB$v!sB&!u9&!so1!sC&!s&$2!s`3w!s`?w!s`,!v/SzQ1lfy!v/3w!v/'vfuQ1pft!v/,x!vL$!v/$!tm-y!tm?z!tm,g012]!toC5flushp,2ra!t|1p,2HHO<!v:$KQ1A!s?&sp!tH$!s0$g0146S2KQ1HQ1G!#~Y3!#~M$2LO1S2MO1S2NO1S2OO1S2PO2S2QO2O2S2R!t1+Q1Bp,1S!uQ%1Ep,1S!#~/0!#~2-2!$#k0!t;&S!uu$!s$4S2TO2S2UQ!tC'V!tC'LQ1B!wR+O2S2W!tK%!#kL,JO2S2X!sa$S2YO2S2Z!u%/!#bq'O2S2[!sd'u!sd0\!sd&]O2S2^!sd1w!sd,_!sd'!#\8'F!vz$!#7K'2S2`O2S2a!sv&bO2S2c!sv/g00VES2d!s{'!sx&!s7'Q1fO2S2e!v#+f!t[1y!t[,g!t['!s:&!wQ3!xG%h!w%,iO2S2j!th&kO2S2l!th114oS2m!z<$!t1%n!tl'!s;'Q2:O2S2o!sk&pO2S2q!sh/6;S2r!sh-s!x0$EQ!s;+!#;#%20O2S2tO2!sp&uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}!~l%2RQ2}!~=Rp+01@Q1lf~!~@3|!~@'{fzQ1p!}w$!~@&}fx!~@&!tA&KQ2VQ2|!tJVDQ1lp+01!#}82p+01!#};&!tr$f~Q1pf}!tS+p+01B!ts$!tV$!tM%KQ2ZQ2{!tVVH!tV&G!tV6E!tV-D!t{&p!tN$!t\0F!u&'!t_$!tV%KQ2^Q2z!t_VL!t_&K!t_6I!t_-H!u+&!t_$F!t_0J!u3'!t_$!tV%KQ2cQ2y!t_VP!t_&O!t_6M!t_-L!u+&!t_$J!t_0N!u3'!t_$!tV%KQ2fQ2x!t_VT!t_&S!t_6Q!t_-P!u+&!t_$N!t_0R!u3'!t_$!tV%KQ2lQ2w!t_VX!t_&W!t_6U!t_-T!u+&!t_$R!t_0V!u3'!t_$!tV%KQ2qQ2v!t_V\!t_&[!t_6Y!t_-X!u+&!t_$V!t_0Z!u3'!t_$qQ2vg021X!t?&3HWF!#?p+!#6h$MO1S2~O!$-\-!#7v$!s5'!#;d3!#7?$~!#;A/30!#@t$g022n!t<;3O!$/N-!t4%k!t41!sn$!sp&18X!sp@d!sp-L!s5,Q!#>j+6O1S31O2S3!#F3%!v]$^p+01]!v]&\O!$AV$A?S33Q1;O1g024Dp+01_!sI&]!wH%^O3Q1Ng01<kS34Q22Q1;f0O2!sL,!so$9nS35!#AG`!$&j+vg01;CS36g01;nS37!sA-!um&!v+'HO2S38g01<FS39Q34Q1>Q37Q21Q1Lg01=JS3:!se,!$28&1=lS3;Q1>!s9'O2Q1vQ1HQ!s<&!s~$<O<g025YS3=Q1NQ!uu+!vz$>!ux&^!#OG$NQ1>Q21Q3>O1S3?g026@S3@Q1B!sK%2O3S3AQ!tr+!sv$O1!tw$NQ1>O1Q34Q34g026]!su+f1!sI$f0!t3'34f1f0O3g027:!s1$2O3i221ypB0122i231x!s1$3S3BQ3>Q3?!uJ&3?!w|+^O1!s8$@!$Gy%!sW'C!sC&g027]S3D!sK$!t}%>Q1pQ1>f0!sR%!ua$Cg028BS3E!yv+^!t:%!ui'<O<f0O4S3FQ3Ag01>FS3G!#`L/+01!#a+%S3HO1S3I!#Ae%21Q3H!s>%JQ!s[&;f3O2S3KO1S3L!sN-!s7$MO2S3N!sQ$7O1S3O!sG'8O2S3Pg028oS3Q!wW&bO2S3Rg01[BS3S!|r$L!sA,!wF&!x,+!sT$T!s0%3!}I'!s5$Q1B!sU,TQ1B!$:N$S3U!sd,cO2S3V!$KL$>kS3WQ1HQ2PO2S3X!#GL&!z-$Y!u%'P!{L&BQ2Q!$MX&!$Q3%3Z!#D~&!sY$[g01?SS3\g01?oS3]!t&%f1O3pB0000i242Ha!w{$4S3^Q3[Q3\!t6'!t'/!sF$_Q!tl%!#3E$`Q!ta+3!#3v&BQ32!ta3a!s|&!tL%31!tL,!tF'b!tF0!sh0!sF$cg008]S3dg01@SS3eO1Q33Q3e!}c$A_S3f!|2$g01B=S3g!s3+[S3hg01C?S3i!s;'CjS3jg01DIS3kQ3kg01DiS3lg01EIS3m!wP%F4S3n!~`0S3og01FWS3pQ!sA&!w&$qO4g01G>S3rO7g01G^Q!t;&Q3lO2S3sg01H@f0f2!{e$Tg01IRS3t!y0&Tg01J2f0f2O2Q3tO!u\$J^!t/$Bf1O3O4S3ui254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q38f0i287__arith!s<$8i297__sat34!s7$9i2:!s7&5!s7$:i2;!s7&6!s7$;i2<!s7&7!s7$<i2=3z33!s3$=i2>3H!s3&>i2?5cstr1!s5$?i2@!s5$0!s5$@i2A4cstr!s4$Ai2B4Hlb!sB%BO4Q36Q37Q1v!$A?&!s%2vO1S3!s'$wO1S3xO1S3yO1S3zO1S3{O1S3|O2S3}!zD$!#Rs'4O1S3~O1S40O2S41Q!#8S3Q3:!#8%&<Q3|Q40!#5f%!sX%2O<S43Q3FQ3AQ3IQ3JQ3LQ3NQ3OQ3PQ3RQ3UQ!}t$Q3XQ3ZQ3^Q3_Q3`Q3aQ3bQ3cQ3dQ!zo/Q!zj&Q!ze&Q3h!yF,jQ!zQ$Q3lQ!zG$Q3qQ!z,+!t`%4O4Q3rO7Q3sQ3u!x}%!xq%!xh&41f!vu%8!xR%!xG%!x<%!x1%S4!sX%=!w~%!wu%!wl%!wd%!w\'O@g01K=S46g01LJS47g007]!#8@$O2S48!#<&&g01Lf!#=G$1S!#=T&!#=t,O6S49g008=S4:!#9$&BQ1BO4S4;O4Q47Q48Q1vQ49Q4;O4S4<O2Q!#>sdvQ3x!ys,3x!#4V%!y8$2SO1S4=O2S4>!y0CxQ4=!y0'!sX$?O<Q!#>712O2S4@!#<3%_!#>704@O1S4A!#8E+_O2O3S4B!#>2@BQ4@Q4A!tH'A!#=:'_O1Q!#=#$!s0$!#<zCQ!#<u$_!s'$!#<u+_!#<u%1O4S4CQ4BQ!#<p4d!#<p%4DO1S4E!#<H+4D!s>%F!#<p+4O2S4GO1S4H!sN-!s7$IO2S4J!|G'Q!#;D,4KQ!#<S1c!#;|+V!s6%!#<F/c!#<F/V!#<F+4L!w#,dO2S4MQ!}P~!}P,!y$$N!}PD>!}PC!}MI!{6&3xQ3|!{6%4=!~|&O!{-9!z}%4?!#58%42O<Q!x]%4EQ4FQ4HQ!wa+4KQ4LQ!vX~4NQ3pQ!#4wEO!vMiO@Q46Q4<!#3j%3x!#3j&!#3gjv!#3g,v!#3g-!#eb+4PO2S4Q!#3lBvQ4P!~J'!sX$R!#3l-3!#W8&`!#3b,3M!{Y,`!#3Z$S!#3ZB3K!s]$!#In$M!#3Z'`!#3Z'`!#3ZN`!s'$!#3Z+`!#3Z%2O4S4TQ4S!#3Z5e!#3Z&UO1S4V!#32,U!s>%W!#3Z+5O2S4XO1S4Y!sN-!s7$ZO2S4[!#3Z2!~X$\!#3Z2d!#38'4M!s6%!#3Z/d!#3Z-4M!#3Z,]!w#,eO2S4^Q!#3Z~!#3Z'!xn$_!|3DQ!#3Zpv!#3Z+P!#3Z%`!#3Z9!zk$4R!#3Z/!x]$4VQ4WQ4YQ!wa+4\Q4]Q!vX~4_!#3ZI`!#3Zxv!#3Zrw!#3Z,w!#3Z+!z?$a!#3MBwQ1e!#WQ&!sX$b!#3M-4!#e@&a!#3M,4I!{L,a!#3M$c!#@%CG!s]$!#4]$I!#3M'a!#3M'a!#3MNa!s'$!#3M+a!#3M%3O4S4dQ4c!#3M5!$3T%S4eO1S4f!~}-e!s>%g!#3M+6O2S4hO1S4i!sN-!s7$jO2S4k!#3M2!vX$l!#3M2e!#3'+^!s6%!#3M/e!#3M/^!#3M,m!w#,fO2S4nQ!#3M~!#3M&!u<%o!{~Da!#3Mpw!#3M'1e!#3M%p!#3M9!zk$4b!#3M/!x]$4fQ4gQ4iQ!wa+4lQ4mQ!vX~4o!#3MIp!#3Mxw!#3Mry!#3M,y!#@%/\O1S4qO2S4r!#3UByQ4q!~E'!sX$s!#3U/X!~V&b!#3U-ZQ3TO3S4t!#3KCX!sS$!t+%Z!#3K'b!#3K'b!#3KNb!s'$!#3K+b!#3K%4O4S4uQ4t!#3K5!$=f%S4vO1S4w!~{-v!s>%x!#3K+7O2S4yO1S4z!sN-!s7${O2S4|!#3K2!~I$}!#3K2f!#3%+n!s6%!#3K/f!#3K/n!#3K,~!#3K+gO2S50Q!#?r~!#?r'qO2S51!{|Dr!#3Kpy!#?r+q!#3K$52!#3K9!za$4s!#3K/!x]$4wQ4xQ4zQ!wa+4}Q4~Q!vX~51!#3KH52!#3Kxy!#3Krz!#3K,z!#3K-2LO1S53O2S54!#3KBzQ53!~E&!sX%5!#3K/h!~V&c!#3K-jQ3VO3S56!#3KCh!sS$!#3K$j!#3K'c!#3K'c!#3KNc!s'$!#3K+c!#3K%5O4S57Q56!#3K5!$0\$2S58O1S59!~{,58!s>%:!#3K+8O2S5;O1S5<!sN-!s7$=O2S5>!#3K2!~I$?!#3K2g!#3%'50!s6%!#3K/g!#3K-50!#3K+5@!#3K+hO2S5AQ!#3K~!#3K&!xd%B!{|D4!#3Kpz!#3K'53!#3K%C!#3K9!za$55!#3K-!x]%59Q5:Q5<Q!wa+5?Q5@Q!vX~5B!#3KIC!#3Kxz!#3Kr{!#3K,{O2S5D!#?s,5O1S5EO2S5F!#3NB{Q5E!#3N&!sX$GO<S5H!#3Q,y!~\&d!#3Q-{Q4MO3S5I!#3QCyQ4{!#3Q&{!#3Q'd!#3Q'd!#3QNd!s'$!#3Q+d!#3Q%6O4S5JQ5I!#3Q5i!#3Q&KO1S5!#zh,5K!s>%M!#3Q+9O2S5NO1S5O!sN-N!sN%P!#3N2!~L$Q!#3N2h!#3++A!s6%!#3N/h!#3N/A!#3N,R!#3N+iO2S5SQ!#3N~!#3N'!xd$T!|#DF!|#CS5U!|&I!#3Q&{!#3Q+E!#3Q%V!#3Q9!zd$5G!#3Q/!x]$5LQ5MQ5OQ!wd+5QQ5RQ!v[~5T!#3QIV!#3Qx{!#3QotQ1!#eF't!$1h$3Y!#3;9tQ1B!#XV&!{&$!#3L%!#?`-5;!~@&e!#35,5=Q4^O3S5W!#35B5;Q5!#rw&5=!#35'e!#35'e!#35Ne!s'$!#35+e!#35%7O4S5XQ5W!#355!$_M%S5YO1S5Z!~e-Y!s>%[!#35+:O2S5\O1S5]!sN-\!sN%^!#352!~3$_!#352i!~k,S!s6%!#35/i!#35/S!#35,`!#35+jO2S5a!{X|!#XI%BO2S5bQ3pQ3q!{cC3Y!#?]m}Q41Q43Q!wy%5ZQ5[Q5]Q!w$+5_Q5`Q!uw%!#|zL!|d$!#{m$t!|a'Q4<O2fx!$s%Qp+0!$AK$k!yZ-!%Uk%iAS5c!sG$O1Q1K!s}&!s6+g0060S5dg00jVS5e!t9C!t/&kO1O8p+01m!sq%3!sq%SmS5f!s8$Q1X!s_+O2S5g!s/$3Q1:g00;1S5h!yi$<!uW%f0O1g00;dS5iQ1;O1S5jO3O1S5kQ!sP++01nf1O1Q!sB%!$2q,!%RjX!sw$!$D|%m!$D|5kO2O1f;!$De'!sO$!$fB&!vr%n!vr2o!s6$Q5dQ!vhLn!vh&20!sg%3!sg$!vc$oQ!vU-Q!v%1!$>'%!v%=!td,20!tdUo!td'1!sg%!td,20!td?2!td>!weU22!we%21!we6o!we$?!we'!v^%!$fj%!ur,2!urT22!ur'4p+023!ur/3!ur?5!ur@!tRQ3!tR'5!tW$!tR/4!tR?6!tR<!wDV6!wD&5!wD5!uL$1fC!wD+4!wY'!|'$!u`N5!u`'7!tA$!u`/7!u`?9!u`>!sg'8!sg?:!sg:!vGV:!vG&9!vG67!vG$G!vG+8!v\'!vG$!tu$:!tu?=!tu:g029Q!#O-e6Q5DQ5FQ!#N1-!#?C$JO2S5l!#A7$27!$4m05lO1S5!#oi+!u]$3S5n!#B>ClQ5m!#B>&m!#B>&27!#B>&!s0%!#B>I!yJ%7!#B>'!tT$<O<fIO4Q5n!#B;42<!#B;&oO1!#Ah,oO1S5pO2!#B8+LO2S5q!sK0qO1S5rO2!#B512;O2!#B21!s9$!vJ%!v?+;O2S5s!s0%!#B?-2;!#B?/s!#B?'!sa,<O2S5t!sE$!#LPIO>Q5f!y,%g02:f!vg&!$<C&g02;C!xz%1!$=48!$<b$5uO3g02<V!sf&5uO3O3g01N@S5v!%fqE!{~&=!{~6!v-$wO1fKO3S5x!|+&<!x4&S5y!%gQVp+02>Q5xQ1PQ5yO1Q1h!s-&i!s-&j!s-$O?S5z!t,$!w<$1I!sD&!%bZ8!sC&!%b[5!s@&!%b\0S5{O2g02=3!}Ua!vX%5yQ5wfK!#B3$!}X2KO2S5|!|Q&8!}X2|O1S5}!y\,8O2S5~O3S60!}[D|Q5}!}['}!}[+8!}[+8!}[O8!s'$!}[,8O2O<S61O<fJO4S62Q60!}a6=!}a&63O1S64!}?,!s7%5O2S6!#f8';fMO2S67O1S68!sQ-!s7$9O2S6:!}m3<O2S6;!}p3<!}A,t!s6%!}c0<!}c0t!#L|+6<!w0,=O2S6=Q!#L|<p-!%~6+7=S6>Q3eg01RXS6?g01SDS6@!$Q,$SmS6A!sR$vO2S6BQ!s?$Q!s:&!%gG%2S6C!s9'tO2S6DO3S6EO3S6Fg01TVS6GO2!#NA&O3S6H!$S5,UBS6I!t<%U`S6JQ1>f!uH$Kf!#Ne'O4S6LQ!$SO+V>S6M!#No6g01WFS6N!#O38!#W|?bQ3pg01WjS6!%/@$3O2S6P!#OO%S6Qg01Z^S6R!sk7f4O6S6SO7Q5iQ3kO1Q!tn9!tRCg01XMS6TQ!tR&!$zn%2S6U!tW+V!t2+!uGC6Tg01Y4S6W!w{$PQ6UO3S6X!sq&O8O8!#Qw:i2C4__x1!|^$Ci2D4__x!$_`$Di2E4__p!sB%ES6Y!yf+!{1+f0O2S6Zf2O!$gh$B!s0,Q1Ef2f!v{$[!$Z90pB112C!s+$D!s+$ES6\f0Q2Yp+02F!$vE+op+02@O!u#%!#Sg_S6]g02>IS6^Q34!#3n-!~O%E!#9,2!}l$_!$ck&2S6`!$iA,8O1S6aO2S6bO2i2F1n!vA$FS6cQ36!sw&5wQ21!#62,1S6dO2S6eQ6bO2S6f!sN,5~O2S6g!s?$Q39!w&'A!#5@-!s4$!|M$2>gS6hQ1A!$e?%!wf%!$d\&6iQ6eQ6gg02?ES6j!ss'!s%/E!t#0!s19E!sS&3;!tC%?k!tN+@NQ1E!tK&4O2i2G1m!s]$G!u}'k!uL$w!#8%&wO2Q6dQ5~Q3D!#7p,>Q2!#8`$!tP834!se&!wJ'!uW'l!x,-5~Q61O<S6mOBS6nQ6bQ6!$'M%!w,&oO<Q!#8I$64Q66Q68Q!#7J'6;Q6<Q!#6A5WQ1HQ!xP%p!$bL+6aO!$bL&6b!$bL16q!$bL/6a!$bL36r!$bL/!sh0!sF$s!#7a1!s%%!x'36>Q3eQ6?!#7H/3wO2S6t!s:1vO2S6uQ6FO3S6vO3Q6GO2!sf4!s[+u!s/'BQ6DO3O3S6w!s['!#7y'O3!#_@'6I!sT$!s+$!#7e%f2Q!#7~$4O2S6xO4S6yf1!sJ23!sJ&5O2S6zO4S6{O4!#`-'!#8=;VbS6|!#5]7!#8T9!#7g97O6S6}!#6Q@!#7;%[!#7;'~g02A2S70!sA'\O2S7!$-W&O7!tRR8O6S72!tRB~Q70Q5b!t2+S73!#9mD!tVQ9O6S74!tVB!#9J%g01a_S75!x9$q!u~&2LO2S76O3S77O3!#9~$]IS78!sL&11Q2OO1O3S79!#:v&7:!#<+a!t`&UQ71!tB$Q77!#e|&!#='`!sr$!xC'S7;!#<nH!t]&XQ6~O3S7<!sl$!uw+9O3S7=!#<w,!#<{>!#<s$!#<k&H4__x3!s4$Hi2I4__x4!s4$Ii2J4__x5!s4$J!s+$Ei2K4__p!#5|$Ki2L4__p!sd%LS7>!#3V;3SQ1Kf5!#EA$f2f3O3S7?O2Q1Kf6!s<'Q1BO3S7@O2S7A!sB%!#F|$Ef!%9i%!~,$7B!%6=%!#>B%Ef3!&A7$!sH$6O2S7C!#>g'!s5$D!#<l'f4!si%Ef6O2!#6^3!#>}?H!s+$I!s+$J!#?7$!s+$K!s+$LS7Ff0Q2W!#H%%E!#H%%!#HX&EO!%QN,!s7$f7p+02H!#?n+8fqp+02@p+02AO<!#?u@i2M!$nx%!sI%Mi2N!s7&!sT%N!#@?FO4S7GQ5|fJO6S7HQ!#@F53SQ1AQ2UQ6_!vs%6`p,1SO2!#;q%FQ36!sK,5wO2S7I!sN$e!sN%S7J!#VQ$!s=&g!s='KO2g02AYS7LQ7IQ7J!s+$KQ6hQ7IO1!#@1=!#?d&Q6n!#Q?%S!#NO%!th%<O6!#<|T!#;\2!{%3!#;\;yO2S7M!s:1xO2S7N!#;D6DO3S7OO3S7PO3!#;@%S7Q!t&3!sc,BQ6CO3S7RO3S7S!sV&T!sV&!s/+!s_,M!sh4t!tD&U!t?-V!#<\-!#<`;!s+&JQ1>!|X%Wf4!#M\,7Xf2!s5/Yf1Q6{O4S7Z!#<YAQ!#<TP!#:eC!#;v$4O2S7[Q70Q76!#;|C!#:1B!so%!#;a,O7S7\!#;aC|!#9a[P!#xh%2TO2O3S7]Q6TQ!#Nh'!#:LJ!#<%015O2S7^O3S7_!#:e$!#Q:+7`!#;ih~Q76!#;i%!$`_&S7a!#;lf!x3'S7b!suf6~!su+c!su,!wvV!w`&!w9'!#=$$d!wnN7dQ7[!wU4e!#=Q+!#=SH!#=K$!#=C$!#=;$i2O4__x6!s4$O!#=I$!#=A$!#5&;!#=0$!#<r&3f4!#[i%f7!s9'!#=,%fO2O2S7g!#8;%1Ef1!zi$!#T:'Ef2Q7CO2f1O2S7h!s<+4f6!#=4'7O2S7iO2S7j!#=7%!s8$kQ7D!s~,5!s~$Q1Ef6!sE%l!sr'Q7lf8O2!#=Z$m!#=S?!#=YHO!#=_-f0!#=S%C!$&|$7n!#=V+CO2S7o!#=Y0Cf5!#VI0p,1Sf6fTp+02>p+02?p+02@O=!#=b@!#=@H!#==%!#=:=e!#=:,!%S`'!#=?7e!#=?%p!#=?$!sS-S7q!#=D%!sB%g!sB0rO2Q7LQ7pQ7q!s+$rQ6hQ7pO!#=DI!%UF+!s/+!#T+%!t|,!#=Sz1>!#;z2!#<d'7V!sA,!#b6+7s!#;`$S7t!#;c1!#;/$!#;h3!zj$uf5!#;Y+f3!#;e-vO4S7w!#;`q4!#;`F2SO2S7xQ70Q7^!#3w'y!#PaS:O6S7z!#5tAx!#;~/S7{!#<%$|!#<%}~!#;>23~O2S7}O3S7~!#6g280!#<}I!sz%6UQ4o!xv$81!#9=/!#<+g7[Q7^!#<+%!#:>'82!#<+f!xW+83!sug[!su+4!#<+_!vd&!x#+[O3S85!#<+M85Q7x!xC46!#<+d!#;|$i2P4__x!sR%P!#<2G!#<5'!#;z&4f5O3S87!#Q{'!s<%!#<8$88O2O2S89!#;8+3Q7i!#<#%8:!#<L'1Ff2Q1eO2O2f3!#RM,5f7!#<?'8O2S8;O2S8!$Yd%!s8%=Q7k!#<?-1Ff6!sq&Q1Ef7!sL%>!#<F'8>f9!#<F%8?!#<FkP!#<L17nQ!#<2C!%TD-!#8c%f6fS!#<A2>!#<A~34g02BAS8@Q1cQ!#kg+!#X7$F!xa$KQ1AQ6_!%T}$!&rI$!sP%!sn&9O1O1S8AO2S8BO!%WD$di!#~1=f1Q3=!s~&!#m=1=O2S8C!y5%DQ1Lf1!wz$C!t<,:!t<%EO2S8FO2S8G!z9$Q!sU1!#wz':!z@%H!s,%Ig02CPS8JQ8DQ8G!s[2!#jK-C!t:&S8KO1S8LO2S8MO2Q6hQ8DO!#>C-L!#>C/L!s=&6h!t$$!#mg58Nf1f!#>L%!u_%OQ8FQ8MQ!#ms^6kQ8C!up$;Q1>Q8CO2Q8EQ8L!#m9N!#ly':O1Q8K!#~iL:!s'$!#~i+:!$1F$OBS8PO<O6f0O4Q8I!$%>2NO2S8Q!tB&;!$%>08QO1S8RQ5sO3S8!%4yC8QQ8R!us'RO2!s{,!x:&!s0$!uFK;!s'$!uF,;O2S8TO<O<fMO4S8UQ8!%4|52@!$%1%8VO1S8!%tv$B!uC$V!s>%X!$%-+PO2S8YO1S8!$OQ,8!$OQ$8!%4y22?O2S8!%4y22?O!$3u3!sO$]!s0%!$%8/?!$%8-8]!$%8+8^!sd,@O2S8_Q!#EJB!#d';1>!#ZC?t!#Z5+8`!sP&!s/+!sY/7PO3S8a!#pp77NQ6E!#pW5!#p[C6!#FG0zf6!#F=/!sS37WO4S8bO4O4!sa3!s+%x!sg0!#[e,!$&^-O4!#[f~!#[f;2Q2M!ya%cQ!#pt+2Q3~!s<%d!#C`+!#H=Y!t#%!#p^-8e!#p^[!#DmFx!#sM,5!u<%fO3S8g!#F%/!sqB~Q3p!#B;&gQ8cO3!#Fan8fQ8d!#Fa%!#Ht&71O3S8h!tm'!#Eud!x&+S8i!sugf!su+j!#FlB7z!zl<!#M\8;O6S8k!{IR!#N2B!x]Y7xQ8h!x]/!u%:<O6S8l!#d4$!#H5h!s+$!#H#&B012Li2Q4__p!#t+$Qi2R4__p!#t+$R!#6`D!#]^05!#]^45!#HL%m!#8-$n!#BI'f2f4O2S8of!%e~$!#A0%o!'6v+!#HD%6O2S8p!#HG%!sY$qO2S8rQ7k!#H=$f=Q3Sf!tZ&Q1Af6!#tG$Lf5Q1Ef6Q7iO2S8sO2O2f!&CO%!#]Yp!s+$L!s+$Q!s+$Rf0!t]+!&1t'f=!td%=Q2\!uX$!sH,w!sH4a!sH1!#Hc'!sH,e!sj2y!sH4j!vf%!sg%!&/{&!sF-oO!&FS'!#=4',1S!sH-U!sh-5g!s?+p,2sp!wk&p!#Jf$BO2S8t!#>M+FO2S8u!#K,%p+02I!%zG-!#v{&=f6f;p+02!sm$!#a%%@!#K'di2S3Hx!$eS$SO8i2T2H!%sj$T!#B@%!#K'$5wQ6dO3e!#KY%OFQ5vQ5zQ5{Q5v!&kQ$Q5x!#M<,!&|26p!$JM%8v!&k]$!s6&!&s6,!sj$!&sq8p!$Ow%2S8w!&sw'!s;-xO7S8y!sp1!&m08!s[-z!&m6'!s;-{O7S8|!sp$x!sp'!&gg5!sX'6S8}!sS$z!sS%!sJ$!sF-4S8~!sF${!sC63S90!sC$|!$MPX!so+<S91!&[N&!vv$!v<,!uT,!sV-5S92O2S93O2S94O2S95O2S96O2S97O2Q6!%o&$!vQ%P!v<,98!s8$!w%$!$P>$>Q1mQ6_O1fLO3S99!xs<f0!xe,8O2S9:O7i2U1z!z$$US9;!tD'JQ9;g02D9Q1Zp!$QI$!sz+J!'&_'!tc+p+02;fKg01`0S9<Q1>Q!tu-!tr&!tcB!sv&=O1O2O!#8p$Up!%c4$Jp+01F!#fu`!sA$!$pd1!#el$!vs$=!#EFB!#>RE!#\[+9>!#>R'9>!#;MB!ur$Q!#Z;%!t[$?!#8&-f0p!#4G&@O2!#3wdQ!$Dj:!x<$!$@5'Q1J!#m--!sH+;Q6dO2S9@!sG$!s>/5~O2S9A!s>%!#l\?9@Q9A!#Tfap!#P~+8T!$Bu%6mOB!z^$J!#R1%1JO2!$AoV!#mD?!#Mo+v!#NS$9B!s:-w!#Mx3S9C!#Mw2yf!z;'!~\$D!#L]r!#C'96O6S9E!#D'AUQ70!$96,9F!#ls=}!srG!#lX+9G!#JPi6P!#J?$9H!#JS/6~O3S9I!#JSI!$;`KXQ6TQ!s}+!#FX]!#gM<!#Es$4!#E`%1f3!#Es&!$:p&1!#Es$9J!#EG,1f4O2S9K!#EG%!ya$LO2Q!'W+%Ef3!sG%MQ7B!#Dv9!#Dj<!#ek1p!#{<$!#AN&!#Ad%f6p!#eM'O9!#4Jd!#eH,!}i`Q!#8;5!#81D!{L;Q!|^;3O6S9N!z$-!#8;D!xv&!xm&KQ6Zf1O2Q!#8A0!wG%f0Q2Y!$VD,O3!w#e!vvT6pQ6qQ6rQ!$O>3!zx'!#<B2L!w,[S!~XK!~M+U!#6]$O!~c$9!#W94!sv@!s]&!$FS&S9P!~4NE!$\2-f!}G'0!}@&!&_C$!$Dp/!$E6&2O2S9Q!$DI2!$\61!$Cn%!#KK4qO4!xrFM!s+$!$B~H<!#JYFJ!u^$T!s+$UQ1Vp+02<!#o?$Wf0!#>y'5r!#N^$g02ESS9RfLQ1pQ1X!#@P$<!&`'$!#Cs2f0!'`82!w#$1O7g02FiQ1ZQ!#FP=!tj9=!tj3=Q6!'au%Q9RfM!te/=!te6>!te=Q9!&0N$R!#GP&!tH1!#D|%SQ!'c>%!#5u'!&w#%!t[%!vO'1Xf1!t>%2S9T!&Md$!tU-?!'cN$S9U!tX1!sH$N!tL6?!yu%VQ1Wf2!t4&?Q!&dW%;fO!ua%!u}'O!u}&!tc$?O2S9W!#K#$X!tT0@O1f2O3S9Y!tT1f0!#uE%U!#E$/;O!#E$$!tn1!tb5!#E<$!tZ%XQ!t'3!s`<p!y`&!vj&>!xO+9W!v^$!so3!#w9&g02H:p!wh'g02H\S9Z!#Uk%>!#Zw'!wT&Q9SO3!tI$TQ!sL+@f3!sL%3!v5%2!u[2f1Q1Wf5!t`&B!#vz+?!#oF%9[O2S9\!wD%R!wD&5!sS$O2S9]!zF4CO1f5O3S9^!v<:!tA2!t;%!v;+!#Hi&@Q9]!v;%!sn2O3f1!uS&A!'n]$2I@S9_f5Q!tz%`!ut$L!s6&Q1AQ9[f5O2Q9\O3S9aQ1Wf6!t4&!#yc,!#r/%O2S9b!va'Lf7!sO&D!sO,A!v8'cO2S9d!t/$cf7O2S9e!yY33t!|j%fQ9RfV!v\&9p!#Z_%9g!so%h!v_0GO1f9O3S9i!yu;3tQ1Wf9!ti&F!w<%2S9jO2S9k!vf%E!u/+9gO2O1S9lQ!sx3!vi%Lf8!sR&E!u[,B!u['mO2S9nQ9_f9Q!t/%o!v9&!s6%!uu$jf9O2Q9kO3S9pQ1Wf:!sx&G!tQ$!vt%q!vt,;!sE&H!tD$O2S9rO2S9s!ss$rf;O2S9t!vj5Q3tO2S9uQ9RfZ!vk&=p+02JO2S9vO1S9wO2S9x!vn0KO1f=O3S9y!ut1S9z!t'&9fp!#_$$!tc%Q9vO2S9{O1S9|Q!s]5}!vV'<!sX&Ip!x?'~O2S:0!#6e$!sz121Q9wO1S:1O2S:2O1!to$N!#P1$+02J!sr'Q1Xf!sb$K!{{$!$&~&Ug02Ib!s[$>!tB+IQ:2Q9!%Wa&!'x~&!s@$O2Q3!#g^%!sK%!%$a+!t`&3@Q1B!ub%:3O2S:4!sL%!#Rd+!#|a%!#Q|-!s9+Q1!$%/$!#Ir%0!%4&$!$%2+Q:2Q:4!#S6eH!t|&!#}6&HO2S:5Q:1Q:3!$%#Q9w!sZ&1!#~XCQ9vQ9v!vw&9vO2O<S:6O<OBQ9{!w9,9{O2!%Ph%Lf!#;j&J!|U,GO1O1S:7O2S:8!#7/$!sL,!#|y'GO2S:9O2S::O2S:;!$,H=8Nf=f!%Q3%f=O2S:<Q:!}v'J!sS/!$%A$GO1S:=O1S:>O2S:?!wWfJ!u4&!wW'JO2S:@Q:7Q:>!$,XWGO1Q:=!$'8LG!s'$!tO,G!wd%AO<OBS:B!%xI%:CQ:;!$,\1!&c?$!u8%I!tL&H!%1J$S:D!s7/!|:&21Q:DO1S:E!wt,!z?$FO3S:G!$-$B:DQ:!%c@&:EO2!t0,!we&HO1S:H!uqM!{s&:5O<S:IO<fZO4S:JQ:G!$,y5M!#7j%:KO1S:!%b3,:!%b3$:!%b3+!v7&Lp+02!&>p%2J!v7'NO1S:!%bJ,:!%bJ$:!%bJ/Q1Xf!v=$OO2S:Q!%;60Q!s7$!vq%!#3}$:QO2S:RQ:Q!$-9+Q:Q!$-7-:R!%;-1Q1Xf!vT$P!s:$1>!$/Z+N!%<N4NO!$/W3NO2S:S!s0%!$/W/N!tF0S!%<N5!uL$TQ!#ToC!s%/!$x=9g02J?S:U!s1&h!s-%KI!$uH&:VQ6uO3S:W!$c$$:X!$y6:u!$/D+S:Y!sE,:X!$/X5!$cQ>!$/R0!$Ni-!s2-S:Z!$cn-!$/+1!#aFu!#`7Fg01Z;S:[!s7$!$G^%:\O!$-pB!t#@:\Q6T!#a8+Q!#a8f!$$+-[!$-\&7O2S:]!$$7'!t0`7[!$%c0!#a\J70!#WK+:\!$%k+!$%AbE!$uFC1Q1X!%3l%:^!~d/^!}D%!#am&Lf3Q7EO2Q1Af5f4!}^+9M!$JC$1X!$$T$O2!+5E&!$#RQEf0!#4U%1XfKp+02XO2S:_O2!#LW$XfK!$tE$Vf8f=fF!#ak/!#Wp5i2V3z!&d]%Vi2W3H!s3&W!#X+Fi2X2H!#pA$XO4O8Q9R!#7D%Ip!$uq$!#?@'3Q9wO2g02Kgp!#:p,G!$GF$HQ9!&D@&9w!s\-2Q1LQ:3Q:9O!&0%9!#A^$:6!#=6-9Q:AO<Q!#<D$!#9h$:LQ:MQ:OQ:!%s|22LO2S:`!#792L!#794!sO$a!s0%!#79/L!#79/a!$?j+:b!sd,MO2S:!#u|$!#9z&Dp+02QO2S:d!#9z2d!#9z2dO2S:eQ:!&O=,Q:!&O;/:e!#9z5Ep+02R!#9z'!#8^Q!$tKF:U!s+$VQ6tO3!%21%!#8S97MQ7O!sB'!$`'&!#qq7!s1$9Df5!$@M1!s66zO4!s$%!#7xp!#z,B3pQ!#7p%!$`-$NO2S:fQ7xO3S:gO!$7mGPQ70Q!sS+!#re]P!$u?3!$@?C!v's!#u#'Q!#u#>!#8e@1!#:j/S:h!#:mf:f!$;s/6U!#:bh!s}271O3S:i!u1+j!#;g`xQ6TQ:!$@Q':k!#;jIP!tc$U!#;_/!#;cz!#9~+4f2O2S:l!#49&f0Q:l!#v_2!&7H+!se/!#;j+f2f4O3S:m!#55&!$_T$2Q7@!#<J&6!$t;$!$_0%Lf7Q8!'Ik$f6f!#Qh%5f6!$=$eE!'LG$:_!tP$!#<V$Up+02Xf7f5f6f8f=f>fFO!#<:$!#<L;!s+$V!s+$!#<>G!s+$XO!#Mr$!#9T&I!$]8-!#<&$!#Tb'H!#a?&!#_/$C!$\q,p+02Jf1O2S:nQ!$AJ%p!#UH0I!#UH$oO2S:pO2S:q!wB%!sW3!#:b'I!t9%O2S:rQ8JQ:nQ:q!sU4!#U/3IO1S:sO1S:tO2S:u!$\^$:nO1!#V<@1f1Q8OQ:pQ:u!#Ucl:@Q:oQ:t!#UVWIO1Q:s!#RcL!#^9%!#UV'I!$\0&!$\,':r!#Z1%@!v_&M!wg,J!wg%vO2S:!&^d$!sL-!w\+J!wZ'x!vmA@f@!#Z'%@O2Q:w!sp+!ww4JO1S:yO1S:zO2!w@fM!u$&!u|'MO2Q:vQ:z!wJXJO1Q:y!wJM!xf+!w@'f7O4Q:x!#Yg8!tz$L!t9&K!#VV&{!s7/Q!#Yg+{O1S:|!wR,KO2O3S:}!#YdC{Q:|!#Yd&|O2!t,,!wI&!s0$!uXKK!s'$!v~,K!%mN%]O4Q:}!#Ye5P!#Ye&~O!%m%,:~O1O2!#Y_2Op!#Vt$!to$M!v/&;0!s_/;!$:0$!#H#1O!#X74O!#F++T!s6%!#Go/O!#FN/T!#X&5P!#FGB!$8[<!#W-&7R!#W-&;1!sE&:Y!%Q1C!$^g7!#Va-!%;]-;2!s513!#W#~!s=$!$9+B:]Q70!${@/!#EBY!so%!$^^-;4!$^^yPQ!%;E-S;5!sVBU!#Bp+6PQ!#WS,!tn/!tW9!t&R6~!t&-!$9d~NQ1>f3f2!#B'+7fO2S;6!#A['1!%6|$Lf2Q9K!#AO$!s>$2!#|;'Q8oO2!%dHA!$9O8!}K%VQ!%L70V!#Vj&V!#rZ$Wf6f<O!#A:$!$5R_!#A4$i2Y3Hj!$Sv$YO2i2Z2Hj!vH$Z!s+$0O6O!#s3&!#ul+uQ!#uU6;7O3ei2[2H!#rN$[f!#4e%9~f<O2S;8Q!#kA6f[O2S;9!#k&8;9O1S;:Q:FO3S;;!#87B;9Q;!$sH%Q;:O!#ju-:HQ!#j6';<Q;;!#WL%!$pZ']O2S;=O1S;>!#6j,=O1O2S;?!#6m%:`Q:bQ!#VX%!$oDAQ!#5p4!$GB';1!#5ZC;3f4Q6KO4f4!#TQ&=!s1+!#TA&!s659D!#TQ&S;@!#5M~!#5M:!%_$,S;AQ!#4_F!#ObN:]O3S;B!#Pdgi!#O_/!$GHM72!#OR_!$fF/!yF9!#4C2!#>G%CQ!#4<$Lf3Q9KO!%?d$[!#O>$A!#OH%f:!#NKW!$dA/!'v{'9Rff!$&/%I!#4>%S;D!$1R3WO1fIO3S;EO3!#4x%S!#4x1SO2S;Ff5!sn%S!#5&$6f;f<!#@&$;!#5&j!#4]21UQ3tg02M9S;GO2S;H!#4m8IO3e!#4g+i2\1bn200212\!sN&11000!s'$i2]2!'JO%]!s+$\i2^2H!#D]$^!#5O'mf8O2S;JQ9oQ9pQ!$-h'9sQ!$-E1;HQ9x!tc6KQ!$,+%:0Q3=Q1AQ:8!$fM$AQ::f=O2S;L!$V^@:8Q:?Q:Bf=f=Q:!&to%Q;LQ!#5]-;>Q!#5;j!#sw-!#c<%W!#D6+!#5N7!#4X[;A!#4[::hQ6}!#]fc;B!#3%O!#\xD!#\K,!#3K~!#3K';C!#@I&!#YT$!+Ik%AQ9K!#@B&4Q6!$:m$!%fW$!#3Eo;Ep+02U!#R[%TQ;D!$4$$Q8mQ!~k9fD!~ht;KQ;7!~;0Q;!&2q%Q9yO2S;M!sP-!~e1!~`<!t0$!~Z&!~T,!sUHi2_1!x8%_!#30$Lf4p+02AO2Q9`Q9aQ!$>g'9dQ!$>:4;Gf1O2S;NQ9hQ!$=c<;GQ9kO2Q!$=6:9n!#4ED!sm%3tO2S;O!#4P8P!#4p&N!#6U8Q!#4m&!w+,!sY+O!sY9R!ws4!sb5!th%!#7w$S!sm9T!x8_Q!#7\GS!v29UQ!um7UQ!uP@UQ!u$a!sUM_!sU31!sU;Q8QfMO6!$p7+:f1O3S;Vp+023!%?A%6!yI3!$OX1Q8RO!$M~'NQ1pQ9TO1O2Q!$O13;VO3ei2`2Hi!tw$`!s+$1f0O:i2a2Hc!td$aQ98!$oj&8vp+021O6Q5vQ8yQ97g02MYS;W!$qb+!$wg08wQ8x!&@e'_!$pT_!&nFb6T!&b+E1A!u0$HO!''igQ1AQ21Q1v!v/$O2eS;X!$b>~!$b>R9>Q!$a{WS;!&:$'KQ1Q!$a~;S;Zf0Q2]!%'d+k!$b%~!$b%\!#_55!&B`%g01f;S;[!s1&d!sT$HO2S;\Q6C!#~V'!#BM1S;]!#Pv2K!&1>59DO4S;^!#^qE!#]i9!$gC85O6S;_Q!&+VdU!%sv/!y=,P!#B#U!#vl1Kf!&<@$Ef0Q9Q!$c:+7?!s=&2Q9L!&$V8!#AN6ES;`f0Q2[!$cB-!%+l,!,%A%!zE'mp+01OO6!zJF!$cYMQ6]!${%36cQ7GQ6f!%/d&S;a!%i]<1!+?l-!+?-$!u:-!#Xm%b!vF$!%j,,!+@[+!%j,4!sx58w!sf$5wO2S;c!si$e!+AF-;dO2S;eQ3SQ!sE&g!sE0f!%jF$;cQ;d!s+$fQ6hQ;cO!%jFJ!t^,!s/'!$RW%!u=,!%jF~!$1l9!~@$Q;\Q7NO3Q7R!%L#+;g!~z4!&%?$zO2S;hQ8a!$239;h!$2<,U!$2Z2;g!%L:2S;i!#3;'!%jjD!%hC[!%gJL!%h,&!%g<j!#3U$}!#OFI!%gPD!%f{D!%fNa!$q_$!%f@+!%e`+S;jO!%DVh!%e]K!%e'$!%dr,7i!%dk+!#]P%8O!#6T&!$+f%FQ1H!,Q6$!s>$Bf9O2S;kQ8=!#3#%8sQ1Ef8!s>%!%z'+;lf:O2!$Bo$!#QS4S;m!#QhQ!%did!#5_,G!#7s06f!+@X$p!%dv1?!#8+E!$~TD;e!%@G'@Q5vQ8|Q96Q!#Fq-!%>h08zQ8{!#Fq'[Q!#Cx`Q;YQ!#A{$b!%F?+g!#A{~!#A{_!#A,4!#j}$^!%X|:!#A/Y;_!#4rJ!&2R1]O2S;n!#72$!$}P8!#50\;n!#A_hQ!#@Y$_!+CU-!%EU,!#@Y%!x{'ip+01K!#@Yv!#@8Bw!#@86i!#@8,o!#@83w!#@8@!sx18z!#@8,!&'U&!+Yr,;qO2S;rQ3SQ!sE&g!sE0s!#@8%pQ;q!s+$sQ6hQ;pO!#@8K!t^+w!#@80w!#@8~!#@8&1>Q!#>O,!|]/7Xf2!#Jj18!%='%8O2S;tO4!|t$7vO!%bkrzQ!&&9>8kQ!&%I$!#@%~!~562hO2S;u!~5'!#@?p;u!~53!#>:li2b4__x8!s4$b!#>HJ1!#ta&8Q!%|v&9Q!%|i$!#>a18;!#>a39O3Q!#=Ueb!#=[8!#4`+!#=eGi!#=e,!#5#&6fQp+01I!#=e2@!#58E!#=eEr!#=e1}Q95g02Nn!#=g+!%T_<!#=n'W!%U6$!sWDO6e!#>=hk!%\j+_!#>=g2ge!#>Aq!#],lN!~eJ!&J3%iO2O3S;v!%<;W!s]&!&[h+!%A<Of!$>&$Ef0!tU$!%<$22iO2S;w!%;y8!s[$g!xF,a!xFH!#=[N!#<E%!t/&g02PES;xO2S;y!ta$eQ6!'J,&5wO2e!#>1?;y!#=a/y!#=a<2j!#=K%z!#=K&!+nb+;{!#4S$!sB&g!sB0|!#=H%zQ;{!s+$|Q6hQ;zO!#=HK!+o_'y!#=H0y!#=H~!s%$!&A@,!&U9D!&S3[7`!{4G!$X6+!$07D!&QDC!&PoD!&PBa!}8&!&P4'!&OTf!#<S,!#<?B!&Nu$7h!{J$wf!#pK$7jQ!&N84iO2Q7lO2Q!&Mvw!#ReH!#33&6fP!#;g2=!#3DE!#;gD!~K+5wO2Q;{O2!#;w'>Q5vQ8~Q94Q6^Q1?Q20Q1?!%HU%99!+wx-!%l16f0O2S;}!#u6$!s3%~O7i2c1!+\6$cQ9<!,0G'!#<-&1S<!t3,!uh$!t5>;}Q;~!%eX%cp+01SQ20fyO6!se,=!se>2t!$5~%20O2S<1O7!#U>+>!s^A<1Q6_fLf0!'\N,q!#6D%9!$A],5r!$Np+9O2S<2O3S<3!$AbB5q!s`$;!si%O2!t$,!$Rs%!s0$!$RsJ9!s'$!$Rs+9O2O<S<4O<fKO4S<5Q<3!$Ry5>!$Ry%<6O1S<!#v&$BQ21Q<6!s>%8Q3G!&7,$<!'u^&8RO2S<:!$R_2=O2S<!'6Q3=!#E}&Q6=!s6%!$Rb/=!$Rb-6=!$sS+<!'6Q,>O2S<!#y>}oQ6TQ3!+5mC1!+ph,!+a>&!#yHBS<>!}ZGQ!#yK%!,xC&!t/,S<?eQ!x+%<7Q<8Q<9Q!wB+<;Q<<Q<!#EDHu!{T,f[!#EEg!teS!%Z\~!%Z\QXQ3p!#E-T!#Qb2o!%[;&<@!#EG/S<A!%Z\^LQ1Ef0f1!%ZT8!y0%!#:r%!%ZVBsQ2t!xf-]!%ZPr!zY`6YQ!'9Y,!-&4+fpp+02A!'9Yf!#Fy/9O!'9Q,8C!'9>+<!'2X&!%sf,8!s:%S<!%i5%Q6_Q<2O2S<D!'8aB6iQ8BQ<D!&IBb6_Q6!+`,%!#Hu$8AQ<2!$glW9O1Q<2Q<4O<OBS<E!'7:%6oO<!}}kQ7>Q!&~S&8tQ8u!#A-0F!%0x$!-%N+f8frp!&-@'!&~?B!s+$!%b%N4Q<CeQ5qfK!&RP1!xt&!#c$'!#>B,!|l+Q2t!#9|$F!&M[$1AQ<B!sP,!#M76<F!wj$S<G!yT&!,;#-<HO2S<IQ3SQ!sF%<D!sF1J!#M<$<GQ<H!s+$JQ6hQ<GO1!y~G<!u</!s0,!yP%!u+/<O6!}h_!#]W>!#MB-!#{/~!#{/AX!#acQ!#z0~!#z0I!#93$!#z07<K!#z-~!#z-Df!{k$L!#bM%8<Q!&_P5!#:0'6!sK%>O2Q!&_;}!#Df$D!$X'1DO!'361D!#M}$!-<Y,!#;O/6fOp!#M|'!#9d$>!#4/E!#3{EI!#3{&O@i2d2Zi!sA$dQ<!#K{$8~eQ5vQ90Q93!#yh-!,Gb+!#KP25pQ!'`L$1>Q1pf0O1g02QS!'Xw-Q1BO!&Dv$!#cT+O!#X`G!#EuI<?!#cyip!&AF,[!#{9~!#{9_!s%%!$gY'!$1J'!#qp7!#qe&2!$v-2!%N+9O4f!$vk69D!sW;f5Q:Z!%=JG!%;WY!$rG'!s/$8d!&Sj+!&V$%<MO3S<N!#|OS8!%8#`!tg&UQ8fO3Q70Q<N!#qm2<AO!%7Yv!%70$!#g'%9M!#HW,D!#Qb%9MQ8p!$0h'3!#5^-4!#Hh4!#5MNEf0Q2nQ29Q!,se'!%4+&Q!,[l0!s>+O2O1!|g-]f~p+01C!&/&G!$##p!#4u,!#B'+6!$^3$!''4-m!#B$=!sm;5!&Lh$5wO2S<O!sp$e!sp/S<PO2S<QQ3SQ!sF&g!sF1R!#BD%OQ<P!s+$Rg02S3!s1$OQ3;p-0Q<OO2!%jJ/!''f?!,X@+m!#BT1m!#BT0!$#7|1!#4[,!$?N8S!$@G+<S!$@G9{O2S<T!sd,!'BM,!sX3!sM0!$@R3<S!$@R2!%,8=7W!$v@'!$$z$9O2f:!#6&/!$3'0!sc0u!%LP'!sc%:!sc43!sW0;t!sE/!sQ1!$&4r8lQ!',GU=O6!$&L~!$&L,!s/&!#87$!,P~$SO1S<UO1O2!#8O+!s6%O3S<V!$&fp!&K&$<M!#7w2!#8v_<M!#8v%V!#8v3K!#n:k!#Gs$bi2e4__x9!s4$ei2f5__x1!#3-$f!#9O%B!$'|E!s%%!$+&$:!$+&';!$+&81Ef9f:O2S<W!$+3';k!$a5&Ef4f:O2Q1Ef;f<!-o6$!s_$7f9O!$D#&:!#\?'B!sS$;!#IE,7!#:e-!tN%<W!#\m&Q<Wf;O2f7O!&`UF!#I_Z!$,Z$e!s+$f!#;V$!s+$!#p\+!#;_1!%w/$<X!#ptB!#<%4G!#<%&S<Y!#<+,6fOf|p+0!&0[%!#JE+OC!#<=E!#J@EQ!$-+,90!#J,$1Q92g02SY!'~td!u$$=Q5wfK!#q&+p+01KQ6]Q!'W\88@!+6rL=O1O8!'+T4g02ToS<ZQ!,Bq'5gQ1X!sd+O2O4Q6>Q48!sH+p,1Sg01P7O4S<[!sC2!&ZA-!s`4!,qO/!sC5!$=1&2`!sC5!,pQ-!s`5!$#I&;x!s`6!#=y'5pO4Q3dQ48!#;++O3S<\O3S<]O3!&ce$Q<ZQ<[Q<]!s5%g02VD!&\g/<\!sO&!#Mq^!#3F%!#jXT!'zhI!%??%!'zU+!#6?F!td&9?!${@$<L!#ht6!&[Q%!v1+!|s%!#Ozf!#f@$6eQ2X!#EI%g!s1%!#C\IXQ2X!#CN&X!&Yju1>Q!&Y<4!#PE&!#A#1{O!%v|~!%v|6~Q!'[X1!'oJF!#=7H!'XH'!&{_'[O3S<^!#>DI!$-5,!t>@!'l^$!#@z'<^!%uTn!#=k=!#=\$5Q:mO2Q!'kZ$AQ1Ef2f5O2Q8qO2Q!'j{'9M!&v'$Ef3Q7C!#<B;!#P<C!#;d0p!&X#7!#k:+!&X0-:!|xeO4O7O5O5!#97O<O1O8!&r`2!#5Ze!s%%!+4M+!|g0!#ZD+;2!%PdK!'&:a!z?+8d!#En$!$4~+!#6yM!s[+!zxW!z`1!#Wc'KQ6[O3Q1Af2Q9M!$p\GIf0Q<X!#B\%<Y!#AY%!$VbG!#wJN!&l1&:!%w\%8Cg01gMS<_Q19f0O2S<`!#fw$<`!#wm+!%fV'!+Ll/@!+Ll9!#@?$!t2,6_Q!s{-!'EU$f3f1f2!'E;-8CQ!tS%1O2S<aO2S<b!sY$aQ8FO2S<cO2Q1KQ!s<,!'D^$<dQ8JQ<bQ<c!sB-!'D5%<bO!%fU@Q<aQ<!,@W%Q<aO2!'Cm%!'AI,<dQ!'?2$8WQ8XQ8ZQ!'>9'8\Q8^Q!'<{E!y>1!|W%!$o|1!'p--u!#VP,e!#UO&e!#VY3t!'<S,!su6!+-H6!#V/;!#e=2!s6'4Q!'<M%!#;rv!';oB!':^$!#;r-!':^z!&m2$!'oEJ!%Yw,9H!':@s71!#=_'!&n]V!%\Dh9I!%\D1!$DG~!$DG'!'5^'9K!%\9+1EQ9K!'5U'8rQ7D!%C;%4!'5#/4!#>#%!#SE?!$DQR8tQ!'1e;!#4^$=O2!#>?,!'1m,C!$&SG!#7dA!s+$!+$n+!'1]&!#R@%G!&b7%!'%v%!+Ru%f0!-\'1;b!+SE8;o!-QQ=!#QC&!-Ma565!#Uw+!sI$S<f!-J>3!s9$!-Gd$6!/+6/!uA&Up+01J!%:@,92e!%Z:&!#ai%!+V_Xp!'/vE?eQ5zep+01gQ5{!tF$i2g2M!&8N$gi2h3HGR!tv$hi2i3_H!u'%i!%=j$n2!%>J$00012!s/&!sF$_i2j3_!%`p%j!sSEk3_!%Rt%k!sSEl2_!|g%l!sR?2!sR$m3A0!uC%mi2n3A!zD&ni2o3A2!,xn$oi2p3A!}{&pi2q3A2!$9w$qi2r3A2!#P;$ri2s3A!~P&si2t3A1!t%%ti2u3Hlb!s3$ui2v2bs!s2$vi2w4Wl!s4&wi2x3Wh!s3%xi2y3Ww!s3%yi2z3HIN!uL$zi2{4HOU!{J%{!uZ+0!v-;|5Hstr!+Gm$|!v]E}3HPB!s3$}!sSE~3HH!#4z$~!sSD303HPVpB0130!sSE12HW!sR$1!sRE22HS!sR$2!sRE33Hsp!sS$3!y5D343Hol!sS$4i353Hao!s3$5!w;D364Eout!sT$6!sTE73Ein!sS$7!u8E82Lh!sR$8!sRE92L!uc%9!sRE:2Lw!sR$:!v7E;2HC!sR$;i3<2HM!s2$<!u_E=2Z!va%=!sRC!s+$d!sxE>2Zs!sx$>!sRE?2C!vX%?!v+E@2C!vX%@!sREA2C!vX%A!vXEB3HS3!sS$Bi3C2HR!s2$C!u3ED2H!}M$3D!sR'10!t3;E3Hw'!sS$Ei3F3Hl!tm%Fi3G2Hf!s2$Gi3H3Ho!z4%Hi3I2H!s2%Ii3J4Hof!sM%Ji3K3HDI!s3$Ki3L2!t#&L!tf$F!s+$ci3M1!sV%Mi3N3!sc'Ni3O1X!s1$!#@g$Gi3P2m1!s8$Po").
Qed.

Lemma call_mcwin : forall regs m1 m X off srcA (f : Z -> Z) a n (ra' : word) (w' : arr),
  DI m1 m X -> ret_ok ra' -> getr regs 1 = ra' -> getr regs 10 = zw (W + off) -> getr regs 11 = zw srcA -> getr regs 12 = zw n ->
  rdn DPImg.psegs m (zw srcA) (Z.to_nat n) = Some (fbytes f a (Z.to_nat n)) ->
  0 <= srcA -> srcA + n < 2 ^ 64 -> (W + off + n <= srcA \/ srcA + n <= W + off) ->
  0 <= off -> 0 <= n -> off + n <= 2 * ws ->
  (forall j, a <= j < a + n -> 0 <= f j < 256) ->
  arr_len w' = arr_len (ds_window X) ->
  (forall i, 0 <= i < 2 * ws -> arr_get w' i = if (off <=? i) && (i <? off + n) then f (a + (i - off)) else arr_get (ds_window X) i) ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_memcpy) : word) m s6p_rom)
           (mkst R ra' (wbytes m (zw (W + off)) (fbytes f a (Z.to_nat n))) s6p_rom)
    /\ DI m1 (wbytes m (zw (W + off)) (fbytes f a (Z.to_nat n))) (set_window X w')
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r).
Proof using HWF MEMCPY.
  intros regs m1 m X off srcA f a n ra' w' HDI Hret P1 P10 P11 P12 Hrd Hs0 Hs1 Hdisj Hoff Hn Hon Hf Hlw Hw'.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & _ & _ & _ & HM & _).
  pose proof HM as (_ & _ & _ & _ & HGR).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & _).
  pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws. mappedF 2%nat M2.
  destruct (MEMCPY m regs (W + off) srcA (Z.to_nat n) (fbytes f a (Z.to_nat n)) ra' Hrd
              ltac:(lia) ltac:(lia) Hs0 ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply HGR; apply M2; lia) Hret P1 P10 P11 ltac:(rewrite Z2Nat.id by lia; exact P12))
    as (R & Hms & _ & Hfr). symex_pc_lit_in Hms.
  exists R. split; [exact Hms|]. split; [exact (DI_st_win_f m1 m X off f a n w' HDI Hoff Hn Hon Hf Hlw Hw') | exact Hfr].
Qed.

(* the two scalar stores deflate_stored makes that DeflKit6p has no DI_st_ for: matches (S + 5928), high_water
   (S + 5952); DeflKit6p's scalar_head / di_scalar pattern *)
Local Ltac other9 A :=
  apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.

Local Ltac scalar_head6 UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (DeflKit6p.BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6p_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6p_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6p_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9 D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact G | intros x Hx; apply DeflKit6p.HFS_d; cbn in Hx; unfold ds6p_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_matches6 : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5928)) (Z_to_le_bytes 4 v)) (set_matches s v).
Proof using HH. scalar_head6 (dsl_upd_matches DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_high_water6 : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 v)) (set_high_water s v).
Proof. scalar_head6 (dsl_upd_high_water DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Local Ltac di_scalar6 BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (DeflKit6p.RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].

Lemma DI_st_matches : forall m1 m X v a, DI m1 m X -> a = S + 5928 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_matches X v).
Proof using HH. di_scalar6 BR_st_matches6. Qed.
Lemma DI_st_high_water : forall m1 m X v a, DI m1 m X -> a = S + 5952 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_high_water X v).
Proof. di_scalar6 BR_st_high_water6. Qed.

(* the two sources: the input (from any offset) and the window itself *)
Lemma rdn_input : forall m1 m X a n,
  DI m1 m X -> 0 <= a -> 0 <= n -> a + n <= arr_len (cs_input (ds_strm X)) ->
  rdn DPImg.psegs m (zw (INP + a)) (Z.to_nat n) = Some (fbytes (arr_get (cs_input (ds_strm X))) a (Z.to_nat n)).
Proof using HH.
  intros m1 m X a n HDI Ha Hn Han.
  pose proof HDI as (_ & (_ & _ & _ & _ & Zi & _ & _ & HC) & _). pose proof HC as (_ & _ & _ & Ein & _).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & _ & _ & HIN).
  unfold zsl_input in Zi. rewrite Ein in *.
  apply (cells_rdn DPImg.psegs m INP (arr_len (cs_input (ds_strm ds)))); [exact Zi | lia | lia | lia | lia].
Qed.

Lemma rdn_window : forall m1 m X a n,
  DI m1 m X -> 0 <= a -> 0 <= n -> a + n <= 2 * ws ->
  rdn DPImg.psegs m (zw (W + a)) (Z.to_nat n) = Some (fbytes (arr_get (ds_window X)) a (Z.to_nat n)).
Proof using HH.
  intros m1 m X a n HDI Ha Hn Han.
  pose proof HDI as (_ & (Cw & _ & _ & _ & _ & _ & _ & HC) & _). pose proof HC as (Lw & _).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & HW & _).
  rewrite Lw in Cw.
  apply (cells_rdn DPImg.psegs m W (2 * ws)); [exact Cw | lia | lia | lia | lia].
Qed.

End Glue.
End FXG.

(* K34 r0 R by walking back through the fr hypotheses (forall r, reg_in r L = false -> getr R r = getr Rp r) and the
   K34 facts of the compositions to r0 *)
Ltac k34_chain :=
  lazymatch goal with
  | |- K34 ?r0 ?R =>
      first [ exact (K34_refl R)
            | assumption
            | match goal with
              | Hfr : forall r : reg, reg_in r ?L = false -> getr R r = getr ?Rp r |- _ =>
                  apply (K34_via r0 Rp R L); [k34_chain | exact Hfr | reflexivity | reflexivity]
              | HK : K34 ?Rp R |- _ =>
                  apply (K34_trans r0 Rp R); [k34_chain | exact HK]
              end ]
  end.
