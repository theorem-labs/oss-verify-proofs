(*                   (zlib 1.4): the P twin of flush's 1.4              (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_4p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflKit6p () := KReplay.lz_vm "##}@I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface3arrI!szk<DeflateState5cstrm00I!vZ=Z00C<!tJZ4D17b3D6P9DeflKit6p3FXG4Walk2RZ!vh25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!xW>Z01!s`>tC!vcx9ds_w_size!uG82eq!uF>6modulo!sF<3pow!ug@2C9!uKZ2E16MemRel5cells!v<\!xU$2DP5DPImg5psegs!td_8DSLayout8p_wind!ux/!}&23nat!}n/!sE71!}Fs7arr_len!s~xget!vZh6p_prev!srkhead!sr`Z!sr&;zsl_scalars!tkkstrm!tkh9zsl_input!{sa3D6P<DeflBlkApi6p8zsl_outA!#6Jw6RZmisc!t&x3CSTC8!t#Z7CatExec6wbyte!x^`:SymEx2Expr2zw!#6-<add!sC=mulC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!u7%!~Pwset!x$x<region_facts!#@iF1!#;fx<ds_hash_size!~Qh=p_pending_buf!u+y>ds_lit_buf!u-d!#3e&6zp_out!#>K<of_natC!#E8;length!ugy:cs_out_rev!t/y7ds!#7P$!y|ycs_avail!w$$!wtg5zp_in!t|y8cs!#9^%!~Xw8mapped_iK!#Eg64True01I!sB=0C4!z`&9micromega;ZifyClasses;rew_iff!yB$!sm2Peano2lt!siB5mkrelI!#C??!#G\34Znat5Nat2Z6inj_ltK!#H@:1!#DB;4list01I!tn5:ZM!ty,!t?$!wW$!#M5-!sr80K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!x$7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!#Vl-!sF81!t@A=!t@0C!y7<4find!#OGe6!~o%!#9O;3fs!#9l,5Lists7ListDef3nth!v+=prod!#X@]!#GT83ZRFK!tAA1!uB=snd!t^r5rod6p!wNf9!s7$_o!#8Fy3GD!#VH=subC!#6,63not!w4<!#]k&2!sa88eq_ind_r!#7-73and01!#;$xapart_ij!#Jq_FillWinMem5!sv$!yMr:zr_!#HR$s!yRfAcells_write_other!#6=H3!#:<?2!#9vE8!sJF5!#8=D!t9G3!#=MA!sj7!#=M:2!v>D5Psatz06!sOK!tLO1!w=@3!x&I!#<3E!w?F3!sIE7!uPN3!vMK5!sOK7!#V_cD!#M0$_!#T\/!#ee8or!#BSG6!#5G76!#5G$!#3/iSlow6_1p;!~9$16_set!vRK4!xC>3Pol!#G$-!#g]53!#Wqr;!#dC%_se!#N=hA!#a_,_fram!#T2h8zsl_SIZE!#T4<to_na!#mCz!#Sl$!#O`z9!#a@$_st!#9he;sub_franges!#c>xin_GDo!#P9A7!#P|%!sMB9and_morph!#@98!#Qf$fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#RdDapp!#RE=9is_nonneg!sp69SatDivModCZ_mod!sP&!sW'!{F;>pow_pos!sNC:pow!tK+!#|m>;bv_unsigned".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Record DKH (ROM : (word -> option byte) -> Prop) (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs)
           (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z) : Prop := {
  dsh_L : ZRH6p K mem S sp p zp ds;
  dsh_ret : ret_ok ra;
  dsh_zr : ZR6p mem S p zp ds;
  dsh_flush : 0 <= flush <= 5;
  dsh_wf : DWF ds;
  dsh_rom : ROM mem;
  dsh_roml : rom_local6p ROM;
  dsh_K : 0 <= FR <= K }.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z).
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

Let HL : ZRH6p K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.
Let HKF : 0 <= FR <= K := dsh_K _ _ _ _ _ _ _ _ _ _ _ HH.

(* [comment removed for export] *)
Definition Fd : franges := ZRF K S sp p zp ds.
(* [comment removed for export] *)
Definition GD : franges := (sp - K, K - FR) :: tl Fd.
(* [comment removed for export] *)
Definition GDo (st : cstrm) : franges :=
  [(sp - K, K - FR); (S, ds6p_SIZE); (W, 2 * ws); (PV, 2 * ws); (HD, 2 * hs); (PB, PBL); (strm, zsl_SIZE);
   (OUTB, Z.of_nat (length (cs_out_rev st)))].

Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc Fd mem S p PBL).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma region_facts :
  K <= sp <= 2 ^ 63
  /\ (0 <= S /\ S + 5968 <= 2 ^ 63) /\ (0 < W /\ W + 2 * ws <= 2 ^ 63)
  /\ (0 <= PV /\ PV + 2 * ws <= 2 ^ 63) /\ (0 <= HD /\ HD + 2 * hs <= 2 ^ 63)
  /\ (0 <= PB /\ PB + PBL <= 2 ^ 63) /\ (0 <= strm /\ strm + 112 <= 2 ^ 63)
  /\ (0 <= OUTB /\ OUTB + (OLEN0 + AV0) <= 2 ^ 63)
  /\ (0 <= INP /\ INP + ILEN < 2 ^ 63).
Proof using HL.
  pose proof (zrh_sp _ _ _ _ _ _ _ HL) as Hsp. pose proof (zrh_W _ _ _ _ _ _ _ HL) as HW0. pose proof (zrh_in _ _ _ _ _ _ _ HL) as HI.
  pose proof (zrh_rng _ _ _ _ _ _ _ HL) as HR. unfold zr_regions, ds6p_SIZE, zsl_SIZE in *.
  repeat match type of HR with Forall _ (_ :: _) => apply Forall_cons_iff in HR; destruct HR as [? HR]; cbn [fst snd] in * end.
  repeat split; lia.
Qed.

(* [comment removed for export] *)
Lemma apart_ij : forall i j, (i < j)%nat -> (j < 9)%nat ->
  apart (nth i (zr_regions K S sp p zp ds) (0, 0)) (nth j (zr_regions K S sp p zp ds) (0, 0)).
Proof using HL. intros i j Hij Hj. apply apart_get; [exact (zrh_apart _ _ _ _ _ _ _ HL) | exact Hij | cbn; lia]. Qed.

(* [comment removed for export] *)
Ltac apartF i j H := pose proof (apart_ij i j ltac:(lia) ltac:(lia)) as H; unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE in H.

Lemma mapped_i : forall i, (i < 8)%nat ->
  mapped mem (fst (nth i (ZRF K S sp p zp ds) (0, 0))) (snd (nth i (ZRF K S sp p zp ds) (0, 0))).
Proof using HL.
  intros i Hi. pose proof (zrh_map _ _ _ _ _ _ _ HL) as HM. unfold ZRF in HM |- *.
  do 8 (destruct i as [|i]; [apply Forall_inv in HM; exact HM | apply Forall_inv_tail in HM]). lia.
Qed.
Ltac mappedF i H := pose proof (mapped_i i ltac:(lia)) as H; unfold ZRF in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE in H.

Lemma BRH_d : BRH Fd S p PBL.
Proof using HL.
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). apartF 1%nat 5%nat Ap15.
  unfold BRH, Fd, ZRF, ds6p_SIZE, dsl_SIZE. split; [lia|]. split; [lia|]. split; [lia|].
  split; [apply sub_franges_later; apply sub_franges_here; unfold ds6p_SIZE, dsl_SIZE; lia|].
  split; [apply sub_franges_later; apply sub_franges_here; unfold ds6p_SIZE, dsl_SIZE; lia|].
  split; [apply sub_franges_later; apply sub_franges_here; unfold ds6p_SIZE, dsl_SIZE; lia|].
  do 5 apply sub_franges_later. apply sub_franges_here; lia.
Qed.

Lemma HFS_d : sub_franges Fd S ds6p_SIZE.
Proof using . unfold Fd, ZRF. apply sub_franges_later; apply sub_franges_here; lia. Qed.

(* [comment removed for export] *)
Lemma in_Fd : forall x,
  (sp - K <= x < sp \/ S <= x < S + 5968 \/ W <= x < W + 2 * ws \/ PV <= x < PV + 2 * ws \/ HD <= x < HD + 2 * hs
   \/ PB <= x < PB + PBL \/ strm <= x < strm + 112 \/ OUTB <= x < OUTB + (OLEN0 + AV0)) ->
  in_franges Fd x.
Proof using . intros x Hx. unfold Fd, ZRF, ds6p_SIZE, zsl_SIZE. cbn [in_franges]. lia. Qed.

Lemma in_GD : forall x,
  (sp - K <= x < sp - FR \/ S <= x < S + 5968 \/ W <= x < W + 2 * ws \/ PV <= x < PV + 2 * ws \/ HD <= x < HD + 2 * hs
   \/ PB <= x < PB + PBL \/ strm <= x < strm + 112 \/ OUTB <= x < OUTB + (OLEN0 + AV0)) ->
  in_franges GD x.
Proof using . intros x Hx. unfold GD, Fd, ZRF, ds6p_SIZE, zsl_SIZE. cbn [in_franges tl]. lia. Qed.

Lemma GD_Fd : forall x, in_franges GD x -> in_franges Fd x.
Proof using HKF. intros x Hx. unfold GD, Fd, ZRF, ds6p_SIZE, zsl_SIZE in *. cbn [in_franges tl] in *. lia. Qed.

Lemma in_GDo : forall st x,
  (sp - K <= x < sp - FR \/ S <= x < S + 5968 \/ W <= x < W + 2 * ws \/ PV <= x < PV + 2 * ws \/ HD <= x < HD + 2 * hs
   \/ PB <= x < PB + PBL \/ strm <= x < strm + 112 \/ OUTB <= x < OUTB + Z.of_nat (length (cs_out_rev st))) ->
  in_franges (GDo st) x.
Proof using . intros st x Hx. unfold GDo, ds6p_SIZE, zsl_SIZE. cbn [in_franges]. lia. Qed.

Lemma GDo_GD : forall st x, in_franges (GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 -> in_franges GD x.
Proof using . intros st x Hx Hle. unfold GDo, GD, Fd, ZRF, ds6p_SIZE, zsl_SIZE in *. cbn [in_franges tl] in *. lia. Qed.

Lemma GDo_mono : forall st st' x, in_franges (GDo st) x ->
  Z.of_nat (length (cs_out_rev st)) <= Z.of_nat (length (cs_out_rev st')) -> in_franges (GDo st') x.
Proof using . intros st st' x Hx Hle. unfold GDo, ds6p_SIZE, zsl_SIZE in *. cbn [in_franges] in *. lia. Qed.

Lemma out_GD : forall x, in_franges GD x -> ~ (sp - FR <= x < sp).
Proof using HKF HL.
  intros x Hx. pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apartF 0%nat 1%nat Ap01. apartF 0%nat 2%nat Ap02. apartF 0%nat 3%nat Ap03. apartF 0%nat 4%nat Ap04.
  apartF 0%nat 5%nat Ap05. apartF 0%nat 6%nat Ap06. apartF 0%nat 7%nat Ap07.
  unfold GD, Fd, ZRF, ds6p_SIZE, zsl_SIZE in Hx. cbn [in_franges tl] in Hx. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma GD_img : forall x, in_franges GD x -> IMG6P_LO <= x < IMG6P_HI -> False.
Proof using HKF HL. intros x Hx Hi. exact (zrh_img _ _ _ _ _ _ _ HL x (GD_Fd x Hx) Hi). Qed.

Lemma GDo_img : forall st x, in_franges (GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 ->
  IMG6P_LO <= x < IMG6P_HI -> False.
Proof using HKF HL. intros st x Hx Hle Hi. exact (GD_img x (GDo_GD st x Hx Hle) Hi). Qed.

Lemma out_GDo : forall st x, in_franges (GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 -> ~ (sp - FR <= x < sp).
Proof using HKF HL. intros st x Hx Hle. exact (out_GD x (GDo_GD st x Hx Hle)). Qed.

(* [comment removed for export] *)
Definition CST (w pv hd : arr) (st : cstrm) : Prop :=
  arr_len w = 2 * ws /\ arr_len pv = ws /\ arr_len hd = hs /\ cs_input st = cs_input (ds_strm ds)
  /\ Z.of_nat (length (cs_out_rev st)) + cs_avail_out st = OLEN0 + AV0
  /\ 0 <= cs_avail_out st /\ OLEN0 <= Z.of_nat (length (cs_out_rev st)).

(* [comment removed for export] *)
Definition RZmisc (m1 m : word -> option byte) (st : cstrm) : Prop :=
  rod6p m /\ ROM m /\ agree_out (GDo st) m1 m /\ mapped m (sp - K) K /\ (forall x, mem x <> None -> m x <> None).

(* [comment removed for export] *)
Definition RZ (m1 m : word -> option byte) (w pv hd : arr) (st : cstrm) : Prop :=
  cells DPImg.psegs m W 1 1 (arr_len w) (arr_get w)
  /\ cells DPImg.psegs m PV 2 2 (arr_len pv) (arr_get pv)
  /\ cells DPImg.psegs m HD 2 2 (arr_len hd) (arr_get hd)
  /\ zsl_scalars DPImg.psegs m strm zp S st /\ zsl_input DPImg.psegs m zp st /\ zsl_outA m zp st
  /\ RZmisc m1 m st
  /\ CST w pv hd st.

Definition DI (m1 m : word -> option byte) (X : deflate_state) : Prop :=
  BRm m X /\ RZ m1 m (ds_window X) (ds_prev X) (ds_head X) (ds_strm X)
  /\ (ds_w_size X = ws /\ ds_hash_size X = hs /\ ds_lit_bufsize X = lbs).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma RZmisc_st : forall m1 m (b : Z) bs st,
  RZmisc m1 m st ->
  0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  sub_franges (GDo st) b (Z.of_nat (length bs)) ->
  Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 ->
  (forall x : word, b <= bv_unsigned x < b + Z.of_nat (length bs) -> m x <> None) ->
  RZmisc m1 (wbytes m (zw b) bs) st.
Proof using HKF HL HRL.
  intros m1 m b bs st (HRC & HRD & HAG & MF & HGR) Hb0 Hb1 HG Hol Hm. unfold RZmisc.
  split; [split; [apply (trees_rod_clear_wr R6p _ _ (proj1 HRC)) | apply (rom_clear_wr _ _ _ _ (proj2 HRC))];
         (apply wr_ok_wbytes; [apply wr_ok_refl | exact Hm | lia | lia])|].
  split.
  { apply (proj1 HRL m _ HRD). intros x Hx.
    assert (Hag1 : agree_out [(b, Z.of_nat (length bs))] m (wbytes m (zw b) bs)).
    { apply agree_out_wbytes; try lia; [apply agree_out_refl | apply sub_franges_here; lia]. }
    apply Hag1. intros Hin. cbn in Hin. apply (GDo_img st (bv_unsigned x)); [apply HG; cbn; lia | exact Hol | exact Hx]. }
  split; [apply agree_out_wbytes; try lia; [exact HAG | exact HG]|].
  split; [apply mapped_wbytes; exact MF|].
  intros x Hx; apply wbytes_grows; exact (HGR x Hx).
Qed.

(* [comment removed for export] *)
Lemma RZmisc_mono : forall m1 m st st',
  RZmisc m1 m st -> Z.of_nat (length (cs_out_rev st)) <= Z.of_nat (length (cs_out_rev st')) -> RZmisc m1 m st'.
Proof using .
  intros m1 m st st' (HRC & HRD & HAG & MF & HGR) Hle. unfold RZmisc.
  split; [exact HRC|]. split; [exact HRD|]. split; [| split; [exact MF | exact HGR]].
  intros x Hx. apply HAG. intros Hin. apply Hx. exact (GDo_mono st st' _ Hin Hle).
Qed.

Lemma RZmisc_eqo : forall m1 m st st',
  RZmisc m1 m st -> cs_out_rev st' = cs_out_rev st -> RZmisc m1 m st'.
Proof using . intros m1 m st st' H E. apply (RZmisc_mono m1 m st st' H). rewrite E. lia. Qed.

Lemma RZ_st_S : forall m1 m w pv hd st (b : Z) bs X,
  RZ m1 m w pv hd st -> BRm m X ->
  S <= b -> b + Z.of_nat (length bs) <= S + 5968 ->
  RZ m1 (wbytes m (zw b) bs) w pv hd st.
Proof using HKF HL HRL.
  intros m1 m w pv hd st b bs X HR HB Hb0 Hb1.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  unfold RZ.
  split; [apartF 1%nat 2%nat Ap2; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 1%nat 3%nat Ap3; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 1%nat 4%nat Ap4; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 1%nat 6%nat Ap5; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 1%nat 8%nat Ap8; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [apartF 1%nat 7%nat Ap6; unfold zsl_outA in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _).
  apply RZmisc_st; [exact HM | lia | lia | intros x Hx; apply in_GDo; lia | lia | intros x Hx; apply MS; unfold ds6p_SIZE, dsl_SIZE; lia].
Qed.

Lemma RZ_st_PB : forall m1 m w pv hd st (b : Z) bs X,
  RZ m1 m w pv hd st -> BRm m X ->
  PB <= b -> b + Z.of_nat (length bs) <= PB + PBL ->
  RZ m1 (wbytes m (zw b) bs) w pv hd st.
Proof using HKF HL HRL.
  intros m1 m w pv hd st b bs X HR HB Hb0 Hb1.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  unfold RZ.
  split; [apartF 2%nat 5%nat Ap2; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 3%nat 5%nat Ap3; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 4%nat 5%nat Ap4; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 5%nat 6%nat Ap5; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 5%nat 8%nat Ap8; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [apartF 5%nat 7%nat Ap6; unfold zsl_outA in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & _ & MP & _).
  apply RZmisc_st; [exact HM | lia | lia | intros x Hx; apply in_GDo; lia | lia | intros x Hx; apply MP; lia].
Qed.

Lemma RZ_st_frame : forall m1 m w pv hd st (b : Z) bs,
  RZ m1 m w pv hd st ->
  sp - K <= b -> b + Z.of_nat (length bs) <= sp - FR ->
  RZ m1 (wbytes m (zw b) bs) w pv hd st.
Proof using HKF HL HRL.
  intros m1 m w pv hd st b bs HR Hb0 Hb1.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  unfold RZ.
  split; [apartF 0%nat 2%nat Ap2; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 0%nat 3%nat Ap3; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 0%nat 4%nat Ap4; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 0%nat 6%nat Ap5; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 0%nat 8%nat Ap8; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [apartF 0%nat 7%nat Ap6; unfold zsl_outA in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  pose proof HM as (_ & _ & _ & MF & _).
  apply RZmisc_st; [exact HM | lia | lia | intros x Hx; apply in_GDo; lia | lia | intros x Hx; apply MF; lia].
Qed.

(* [comment removed for export] *)
Lemma BR_st_far : forall m X (b : Z) bs,
  BRm m X -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (S + 5968 <= b \/ b + Z.of_nat (length bs) <= S) ->
  (PB + PBL <= b \/ b + Z.of_nat (length bs) <= PB) ->
  sub_franges Fd b (Z.of_nat (length bs)) ->
  BRm (wbytes m (zw b) bs) X.
Proof using HL.
  intros m X b bs HB Hb0 Hb1 DS DP HF.
  apply (BR_st_other DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc Fd mem S p PBL BRH_d m X b bs HB Hb0 Hb1); [unfold ds6p_SIZE, dsl_SIZE; exact DS | exact DP | exact HF].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma RZ_st_prev : forall m1 m w pv hd st i v v',
  RZ m1 m w pv hd st -> 0 <= i < ws -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  RZ m1 (wbytes m (zw (PV + 2 * i)) (Z_to_le_bytes 2 v)) w (arr_set pv i v') hd st.
Proof using HKF HL HRL.
  ltac2:(KReplay.run1z (kr_t_DeflKit6p ()) [] "#'0Qp%1p%2p%3p%4p%5p%6p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]S1=Q!s%$g0041g005OS1>Q!s%$g005mS1?f8f7f6f5f4f3O6g007ES1@g007`S1Ag008<S1Bf3O2S1Cg008ZS1Df3g0096S1Ep,2dsO1O2O2g00:VS1F!t'%;0S1Gf2g00;PS1Hg00;mS1I!ud$!u\&JQ1IQ16O1S1KO2S1LO2Q1Gf3Q1LO2O3f2Q1?f;f:f9!ts%O6Q!th$<KS1Mg00=TS1Nf;g00>aS1Op,1pO1!sz$3O1g00?oS1Pg00@NS1Q!s8$@mS1RQ1>f:!t}$BES1S!s5&O7Q1@Q1MQ!sy&C]S1T!sy'JQ1P!s%$Q!u0%UQ!sm%9O2Q!sh%9!sh5DiS1V!sh-!s['8!s[+8!s[&g00F5S1W!s`'GFS1X!s`%p,2zpp,1Sf7!uu'HRS1Y!sQ$!sC$f7O4!s?%IaS1Z!s<,3!s<%K9S1[f<f;f7O3g00LUS1\!vs'O4O2!s$,Q1?f=g00MnS1]f<g00O6S1^g00P@S1_Q!v/'g00P]S1`Q1Jf7O2S1aO2!s<$Q:S1bQ1Uf6!x/$;g00R7S1c!w&$f7f5O4f9f8O6f0!vG&=Q!x#3!w-'!vL&<O2S1d!vO&!s3$e!w//>Q!wl0UQ1dQ!sH4!wL7;!wL+;!x%+W!sV&!wB4:!wB$Q!w=%>!w#%:!w=$Q1Z!s7,3!s7$[f?f>!s4%\f=!w@$:!w-3!tk'?!u54!tk$=!tk+=!yn1?!uC4!ue-W!sH&!u54;!u5/?!t|%;!u5+!s7+!u5'@f?!s4%\f>!u7%!u5/Q1?fAQ1]f@Q1^Q!y+-Q!y#%;!sM$1Q!xw%:!xw$?Q!xr%>f;f9O4f=f<!xr-A!u{9?O2S1f!u~&!s3$g!v%/B!v%4fQ!sH+W!sH&!v%4>!v%/B!up%>!v%+!s7+!v%'CfB!s4%\fA!v6$>!v%1!t['C!y{9@!x6+@!y{1C!ti6?!ti/C!tX%?!ti+!s7+!ti'DfC!s4%\fB!tk%!ti,Q1?fEQ1]fD!wj9?!wj0>!wj$C!wj&Bf?f=O4fAf@!wj-E!uW9B!uW+B!uW1F!uW6B!uW/F!uF%B!uW+!s7+!uW'GfF!s4%\fE!ud$B!uW/!t7'G!t76C!t7/G!s~%C!t7+!s7+!t7'HfG!s4%\fF!t9%!t7'Q1?fIQ1]fH!vf9C!vf0B!vf$G!vf&FfCfAO4fEfD!vf%!t}$I!t}6E!t}/J!tl%F!t}+!s7+!t}'KfJ!s4%\fI!u2$F!t},!sl'K!s[%G!sl+!s7+!sl'LfK!s4%\fJ!sn%!sl%Q1?fMQ1]fL!ui9G!ui0F!ui$K!ui&JfGfEO4fIfH!ui%!tZ$M!tI%I!tZ+N!s7%J!tZ+OfN!s4%\fM!tg$J!tZ'!sV$O!sV%K!sV+PfO!s4%\fN!sX%O4!u0%QQ1]fP!u09K!u00J!u0$O!u0&NfKfIO4fMfL!u0%ZfQ!tD%M!tD+SfRfN!tD%Q!tQ$N!tD%!sC$TfSfO!sC%R!sE%O4Q1?fUQ1]fT!t_9O!t_0N!t_$S!t_&RfOfMO4fQfP!t_%[fVfUfQ!t1%U!t>$RO4g00SO!tQ$@Q1Ap,1Kp,2spO2!s4$2spQ1H!}g$Ig00U1S1hQ!s%0!#Bh%iO1S1j!s2%kO1S1lO2S1mO2O2S1n!t-+Q1Bp,1S!t+$Q1_p,1SQ!#CY%!s%+h!s+1h!s2'!t8&oO1!s$82S1pQ!t@'q!t@'DQ1B!#>_'O2S1r!tH%!#>s,`!uU$!#E^+S1sO2S1t!ss$S1uO2S1v!u8/!wL+O2S1w!sv'!w`+sO2!sa&xO2S1y!sa1V!sa,z!sa'V!tY/g00UVS1{!#G>,S1|!sx&}O2S1~!sx/g00W9S20!s}'!sz&!s7'Q1`g00XL!st&!w3$4O1S2!t#%22!vQ'23!tv1X!tv+24!tv'!s:&!wx4i!wM,S25O2S26!t~%27O2S28!t~2Z1S29!|&$!t-%:!u&'!s;'Q1_g00[=S2;g00[]S2<!#J1$\=S2=g00]^S2>!v?'!sj$?O1S2@g00_<S2AQ!sD-S2BO2S2C!w\'2DO2S2E!t_/`_S2F!t_-G!yN$_Q!s;+!#:J$g00ajS2H!t+1IO2S2J!t++KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2S!~W&nQ2SQ1?fZQ1]fY!~E9T!~E0S!~E$X!~E&WfTfRO4fVfU!~E%!sw%@Q1qQ2RQ1?f^Q1]f]!t$9X!t$0W!t$$\!t$&[fXfVO4fZfY!t$%!sw%@Q1vQ2QQ1?fbQ1]fa!t$9\!t$0[!t$$`!t$&_f\fZO4f^f]!t$%!sw%@Q1yQ2PQ1?ffQ1]fe!t$9`!t$0_!t$$d!t$&cf`f^O4fbfa!t$%!sw%@Q1~Q2OQ1?fjQ1]fi!t$9d!t$0c!t$$h!t$&gfdfbO4fffe!t$%!sw%@Q23Q2NQ1?fnQ1]fm!t$9h!t$0g!t$$l!t$&kfhffO4fjfi!t$$!sw&@Q28Q2MQ1?frQ1]fq!t$9l!t$0k!t$$p!t$&oflfjO4fnfm!t$%!sw%@Q2EQ2LQ1?fvQ1]fu!t$9p!t$0o!t$$t!t$&sfpfnO4frfq!t$%EQ2LfQQ1\fwfvfuft!#=B%FQ1>!#Cp%xO2Q1s!#;S%!s>-wO2!#6},!sE4vO2Q!#5d+!sE+=Q2HfuO1Q2I!sZ0_Q2;Q2<Q1>Q2=fuO1O2O1S2TQ2A!s4%Q2!#C>&AQ1B!s=,1AQ2@Q2!|z%!s$&Q1?f{Q1]fz!vA9u!vA0t!vA$y!vA&xfufsO4fwfv!yG%!uJ-zO2S2U!v+22U!u}?y!u}>x!u}Cx!u}'VQ2A!s4%!u}5x!u}/V!u}1!tZ1{!wx;2U!tr<y!trCy!tr'WQ2A!s4%!tr5y!tr/W!wo0p+01@Q1]f~!wr9y!wr0x!wr$}!wr&|fyfwO4f{fz!wr4}O2S2X!uf:X!uf<|!ufC|!uf'YQ2A!s4%!uf5|!uf/Y!wX=~!y4>}!tXC}!tX'ZQ2A!s4%!tX5}!tX/Z!w>2DQ1]p+01C!wA9}!wA0|O2O3p+01B!wD%p+01Af}f{O4!x2$f~!wJ3!sH$!uX=!sE%!u[A!sJ&!u^%[Q2A!s7+!ua4!s@,!ud&[!w<3!tC'B!tCFB!tC'\!t%&B!tC<B!tC/\!w#0H!w#&G!w#8!sc%!w&-!vO&!w,%F!w,,E!sP$p+01@!w3%Dp+01C!w6+!uO'D!uOFE!uO']!u5&E!uO<E!uO/]!{$4!t%4F!t%'^!sg&F!t%<F!t%/^!vP-L!vP&K!vP<F!vP3E!vP'J!vP,I!sP$!v2%!vP$!v>$G!z`/!u54H!u5%!tp&H!u2<I!u2/!si1!sA$!s&$2!s\3J!s\=J!s\'!uz&P!uz&O!uz<J!uz3I!uz'N!uz,M!sP$!uB%!uz$Lp+01K!uz%!th-L!th=M!th'g00cIQ1PQ1UO1S2_g00dgS2`g00eCS2ag00e_S2bg00fJS2cQ2_!#jX&!s%'2_O1S2dO1S2eO1S2fO1S2gO1S2hO2Q1DQ1I!#QP,2i!s6$5O1S2jO2S2kg00fbS2lg00gGS2m!tt$cQ2;Q1Dg00gfS2nQ2_Q2ig00hHS2o!sH$iO2S2pQ2hQ2jQ!s:&!sw$qO<g00hbS2rg00iBS2sO1g00inS2tQ!s3&jNS2uQ1>!s3%lS2v!s3'kJS2wg00knS2x!s;'lYS2yg00m8S2zQ2zg00mXS2{g00n8S2|!#KT$ncS2}!tk,~g00oFS30Q!s<&jO2S31O4g00omS32O7g010MQ!t6&Q2{O2S33g010of0f2Q2og011aS34g012AS35O2Q1FQ!s6%af0f2O2Q35O3dg013M!{f$Bf1O3O4S36i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q2kf0i237__arith!s<$3O4i247liafas!sO%4S37O2g013lS38p,3memg0156!tM$>g015SS39g015!w]$1>O2S3:Q2_g016O!#Wz$1Sp,2spp,1p!#^v%2dsO6g017b!s[%Q1BQ1BO4S3;O4S3<O3g018B!sC&3<O3!#I'$[p+01Tp+01S!|k$!~7$g018_S3!{S$TO1Q1@p,3ROM!s6,g01:4S3>g01;AS3!}W%O1p+0!}0%T!#3#$38!s3$g01<ZS3@!u''KO2S3A!s/$3Q19g01=7S3BQ1FQ1;!v1%f0O1g01=PS3CQ1:O1S3DO3O1S3EQ!sP++01Vf1O1Q!sB%!#x?$i251xpB1125!#9l/V!#3F%U!#3F;P!#3F2O!#3F&T!#3F+!vE$Pp+01N!#3F$Rp+01QO6f0Q!vP%V!vP2W!s6$Q3>Q!vF%S!vF%X!sB%!vF-WQ!v3-Q!u_2Y!u_4!uZ1!t?-X!t?2T!t?%Y!sB%!t?-X!t??Z!t?>!vq&Z!vq&Y!vq<T!vq3S!vq'X!vq,Wp!zB'R!vq%Vp+01UO6f0!uK,Z!uK2W!uK%\p+01[!uK/[!uK?]!uK@!t,-X!t,%!uU$\!t,/\!t,?^!t,<!vP&^!vP&]!vP<X!vP3W!vP'\!vP,!}l$!yW$V!vP%Zp+01!#X$$!u9+Z!u9%_!tF$!u9/_!u9?a!u9>!sg'`!sg?b!sg:!ux&b!ux&a!ux<\!ux3[!ux'`!ux,!uL$!xk$Z!ux%^p+01!#Yx$!ts%b!ts?e!ts:g01>2S3!#H|0bO2S3G!s9$!#u7%!u:&e!u:<`O2O2S3H!u=/_O2S3IO3S3J!#}|Ap+01dO2S3K!#sT$!s6+L!#x@,Q3J!tG-JQ1Uf0!sU%!vD,c!tZ$!v=$O4S3MO2O7S3N!sj1!#tw03G!tB,!uo$O!#tv,!sV$!#qg2p+01a!#qj,Q3!#qZ$!s>%4S3!#]J$Z!s>13S3!#^d$!{2$fQ3J!s>&Q!xE%dQ3!~V$b!sm&!#5>$!s$'i261zpB0126g01>PS3R!w`0d!w`<_!w`%S!w`/^O2S3TO3S3U!w`FcO2S3V!vD,c!$#z/Q3U!w]2!vq+!w^,!uK$!{%$]O4S3W!w^%X!sk1!#yW5!v&%2!tJ,a!s`%Y!wh-U!wh9`O6S3Z!wk-U!wS+`O4S3[!wk'!s>/3S3\!wk,eQ3U!s>+]!wn&cQ3W!tX$!sp+!vl$!{S$`O2S3aO2S3!y`$cO2g01>kS3dQ1UQ2_Q2`Q2aQ2bQ2c!s8%!#Fr%J!#D3$3eQ2lQ!#FS0Q2n!v,$J!#F5%1JO2S3f!#Fb$Q2pO<Q2rQ2sO1Q!#F/%Q!#F&%Q!#E}%Q2w!#Dc+yQ2z!s%${Q2|!t6$}!s|,gQ30Q2~O4Q32O7Q33Q36!#D=$!#D1$!#D$%3ef0!#Cu&!#Cj$!uO0!#Ik$2hO1S3!#IK%!#I>%h!#n}$3iO1S3jO2S3k!ug9!uS'Q3hQ3!#I#&!sX%l!ugd~Q!#H3'!sy%m!ugDk!ug3O4g01@IS3nQ39Q3:Q1Ug01AV!#F,?S3oQ3;O4!sY&2_Q!s7&S3p!yA$C0S3qQ1N!z;%!}P<3KQ3LQ3HQ3Ip+01W!wD'!xuf!t8%O2S3rg01DES3sQ3r!v>C1A!tr,!sh'!vP'!#I{&t!tt%p-0!t=$!tz1g01DlS3uQ1>f!tL$v!u+'g01EJS3!u18g01EnS3x!uM9!udFBO2S3yQ30g01FRS3z!s<$3O2S3{!uj&g01G5S3|!ss7f3O6S3}O7Q3CQ2z!w%C3yQ3sQ!t$+S3~O8!vq;i274__x1pB0127i284__p!s4%8!va&1!#{g%f0O2f!#Tj%1B!v]$40!#=z,7!s+$8f0Q1u!yj+fsO!w`%3i29;!#Nn%_de!#OR$9!wr0!#Nf&GYS41Q2sg01H9S42g01HeS43!sD%INS44!sR$UO2S45Q!s?$Q!s:&!$A2%2S46!s9'QO2S47O3S48O3S49g01J7S4:O2!y4'O3S4;!y9-JcS4<!s{$!#WC$!{F%f2Q!yO%3O2S4=O4f!{a+O4S4>!{f+!y[9!wzB!y%%!$$O%2S4?g01KAS4@g01KhS4A!sL$g!sO-!#Wc'4BO2S4CO3S4D!|P+!y?&!tZ:!{2:!z=:5O6S4E!u7@g01LKS4F!tt${Q4DO3S4GQ3sg01LnS4H!u5&11Q1k!w8%I!tz&O7S4J!{@I!t-,!v,%rQ4?O3O3S4KQ3sQ!t4,!xX$L!{g'4MO8!{i=!{a':4__x!s4%:i2;4__x3!s4$;!{u1!s%%FQ1>f!#i1&2O2S4NO3Q1@f!$%>%!sB+!yD$OO2S4P!#~;$4!zO$R!sM&2!sM$!#4{$f3O!sp$S!$/t'Q17!x}%TO2!|y+!}#1:!s+$;!}3,r!#nD+!#@k+fO2S4!#Bc+fZfsO6!#67,!}@,!u]1>Q!}A'MQS4V!|{02dO2S4WQ47O3Q42!sB'7!sE'_O2S4XO3Q4:O2!||/!#90'!|t9!s6%!|z%4O2S4Yf4!|x,!}-$!s_&=!s?1!}8C!{\;~!{_;6O6S4ZO7S4[!|`Z!#7OC0!~0-oO1O2!}x+!ta97O6S4\!~@\!#9/E4?!|F+]!}EB?!u6-oO2S4^!sa+_!#:LP!~83g!~8+`!sy+aO8!}~E!}v%!}n%i2<4__x4!s4$<!}|%i2=4__p!sT%=!{V6!#jg&f0O2S4bf!$<&&DQ1Bf4O2f6!s7&CQ1Df3!z`%cO2S4d!#i^%1_f3!~[&!sC$eO2S4!}7$g!}z2!~$=<!~-%!s+$=!#<A%x!#C0,!~@'p!#UP$!#M-%fofsp+01^O9!~:03FQ2mQ1U!s+$!$6d$!#O%6a!#4,$hQ2;f0!#3~$iQ4TO2i2>1n!vP$>S4j!#31841Q2s!~e-!#=/%g01N=S4k!s1&f!sT$JO2S4lQ46O3Q!#=1$m!#3,%!#=%-n!#3-1!~p%!tq$o!~b/3!~b/S4p!~eZ!#;$A!za7^O3O3!z}$!#:k&S4q!}R\4ZQ!|EM!t\%4`Q3g!tQ&!#;5+r!|5Q!#:}%!{w$S4s!{z4@f3!#:K%0Q4NO!$=c&Q1@f5Q1Df2!#;&$t!#DI%_!#:u$!#;:$u!x[&vQ!#:aJ!{Y%S4w!#s>&p!#Y#%4xQ1w!{`=!{^%7!#:r0<Q1:Q3IO2S4yg01OOS4z!#[|,4{O6S4|!|-/g01PeS4}!uA'!$CG-!#KA&!#<C&e!#Y&$Q4h!uq%4i!$D3,O!w0%>!#MK%!#3i/!|<5!#;x$eO2S4~!s:'k!s+$lQ45O3S50!|8%51!|8&S52!sl4!sa+W!sj4XO3!|~$S53O3S54O3S55!}%2!#=094Yf2!#Fh,56!}3+!#=J&3!}R&5O2S57!}=$58!}=Bg01Q?S59!#:ET!}?5!#9y%iO2S5:O3S5;!{z%!s>&!#GP%2S5<!#<L&!t/F5<Q!sn+!#Mb'5=!~=E!#;zB4@Q5;!#Hw`!#OfF!ur%4O2S5>!umH5>Q30Q5:!#Hf+5?!tn+!woXK!#=q+5<!wu,5>O!zC$@!wTO@!#5@'!wT-AO7O8S5B!#5GU<i2?4__x5!s4$?Q!}W3}!#5J+eO2f2!#54&f2!s7$S5Cf0O2S5DO2!#J+%!#IA$J!{l%EO!$'P+f5O2Q1Df5f6O2O2S5F!t,,3!#Iv-4!sE%GQ1_f5!st&!sY&H!#6\'5HQ1JO!#6s$5I!#6S3!#?:B?f0!#6C:Q!#J@-2fZ!#6Q$8!#6Q/4yQ4{O6O@i2@3Ap2!s=$@Q3RQ3XQ3cg01QcS5J!vd$R!x^$WO2S5K!s1$N!w2$6g01R?!#\m%d!tL+p!#f>/!#n5$p+01R!#6@2!#5L0g01SZS5L!s1%TC!s-&d!~R+M!#5S%8!#?I3!#5D+p!#Tk_!~2%!#F{'!#T'Z~!~5B{Q30!t4,!t6/!sw`!#Ie&O7!|TQ!|=-!#Rk$f2O3S5NQ1@Q40Q1Df!#R/%!{n,!{0$OQ4t!#>IB!zb/Q3Kp+01afU!y%$O5!#=y0!#`{<Q!#`l+!#OxU!#_U-!#_$>!v7-8S5P!#^s+4bf1O2Q!#^b6S5Qf0Q1x!#@M+n!#^e&!uM6!#>p750!{87S5R!{;,>!{;gC!{;J!#ZaK`!#F'05S!#F'W!v8/5NQ!#YE$4u!#E<KS5Tf0!#D~/Q3K!wU,Ufn!#Xm6!wQ:L!s+$M!#L>+!#3n;!#B-$o!#ap/5U!#ap`{!wn$!#Tc'5V!#=J+V!vxIQ!}}/0f1O3Q5N!v^5f0Q1Gp!#~m$!%%:$p+01_!s3$p!$'U$!vQ/O<Q3Gg01UB!#wC75WO6Q3RQ3YQ3bQ3dQ2_Q2d!#r?22d!#r7'21O2S5X!#r#A2dQ21!$<$&!sX$Y!#r#n!sy%Z!{{+!#ng95X!#th@dQ!#t`'1!#r{$5[!uO:!uF$5Y!#tP%!#tEd5ZQ30Q!#t:D5[!#t:4Q3nQ3p!#s]&d!#s]&O2Q!#sU-!$%-33O!#sK+O!#sKf3gQ3sQ3g!u:C1A!tS$J!#s+2!tR&5PQ!#7/$}!u'+fk!#7/C!#6a-!~-,!#cQ63Q4=O4S5\!#WI0!#7=e!#LG'4B!#@s$]!~]+^!#V|Z!#XMS5]!#I=$_!#XP/!#8y,!#8&XQ!#7A$z!$T7+Q3K!wg,Rfk!#i0C!#7G%V!#\z,!#hr35!#hg>!#7:D!#grS4O6S5`!#[c\]Q4E!sd-!#d<$!vzL!#Z}&5!#`F1@Q4b!#LJ$@Q5O!#cs$AQ1BQ4u!#<7A!#ZG&5bf0Q!$U9$b!$u7/5cQ1xp!#ZD7!x-0S5dQ!#Yz0!#M4'!$tc1Q3V!#Yf3V!#YfH!#=L4!#Y^5WO3Q53O3!#=W&!sX%5!#Xp>!#X[,!~Z16!#Xa%6O2S5eO4f3Q!#Xh$!yoC!#So95=!#7}A!}<$!#X/'!y~E!#3/D!#UTb`!t`$!#U;'!#T[$!#TXV!s+$?i2A4__x6!s4$A!xO7}Q5D!#Td'5E!#Td$!#TM+f6O3Q!#T&'4fQ5HO2Q!#SIV!s+$Af0!#4Q,!#SY:!#4i-2fRp!#kd5!#SY,B3Ap!#<\$BQ3RQ3ZQ3a!#AR&f!#AR3fO!$4c,4BO1S5fO2S5g!#AZBfQ5f!#AZ%!sX%h!#AZn!sy%i!#?GCg!#AZ@f!#AZ'5f!#AZ%j!uO:!uF$5h!#AZli!#AZIj!#AZBf!#AZ+g01V^!#A\+!$C47!#A^+K!$>u$!sS?O6e!#@W127!sQ+fc!#@W24e!#S3y}!#>wI!#Gh%5O2S5kO3S5l!#>w:!wcAl!#PP/!#THH!#TE'f1!#3$'!tX%m!#o5'!$'=%25O2!#PV0!#Tf'f0Q24!w%=1!%-?/g01X!t0$n!st$e!#@6-!#U00n!#E#<!#Dy+5\!$$q]!#Gt@!#gV-!|v$o!{_'!#?Y/!#UP:[!#@a]\!#@a3!#thZi2C4__p!$1%$C!w,6!#@p$3!#@z$40!#ek$@Q1Cf7O2Q!#}2M!#A0%!s+$Cf0Q5cQ1x!}2/!#A'1c!#A,&9!yD4BQ3HO2e!#A3+!#|L0!$0Z3!y@>4=f4!yK24Q4YO4S5p!yP^4Z!~<G5oQ5k!#{Q1!#Fi\\Q!#|4]!#HM98O6S5q!#|O0!#{o$!#?vY!z5&!z,=>!$7t-3!#3]$!#|$+6Q4Q!s0%8Q4c!#4,&Q4f!#{w$5r!#]a6!#@#B!zX3!#{y$!#4a,!#|,;!zb+:!#5$53HQ2;!$pZ$5sO2S5t!#5$%!#@H%!#I255n!#Ht/X!#HtE!#Hn'54!#HM-!#I#+WQ!#{C,u!#Hc-S5v!#zX7!{o'2!{o$f1!#T>%w!#HRY!{oF4?Q4D!#tU1!#:mG?!|Dc!#81E!#{EI5<Q30!#fx+!#U#-!v6V!uV&!v<+!#V<'<O3S5xO3S5y!teH!#3p%y!#xV4!#nxR!}|%Q!z;0!#J2$Pf0!zs%5mf!${^$4d!#wR+2!#>Z%f!sJ&r!#J~$!}UG!#vs=!#?5'2!#R{5!|],3!#xP%5t!|]0!};+O>i2D3Ap!#p,$DQ3RQ3[Q3`!#J]&hQ37!#H/0h!#bc+j!#H/%z!#H/9!$z,$q!#H/k31!#H/Iz!#H/Bh!#bc-!%,3$IQ1=!$bS/fQ1^Q4hO!$b8,`O2S5{O3!%Gd-!%en70O2S5|!%[C%!s3$}O7i2E1a!y\$EQ5J!%-P+aO1!tJ+!tG%!t,=5|Q5}O!zV%Ep+01GQ2IfLO6!se,e!se>2J!$cB%2IO2S5~O7!#eZ+f!s^A5~Q4hQ5{f0Q!$X<&!#J`+K!sb,f_!#d:@!xp3!#^s[5`!#bYJ?O3S60Q30!#?M74M!#^PO!#^D,f!$ce$_f0f1O2S61!#J32!$'',!$7Z%!#J?6!#^X%f0Q2GQ2J!vi04!vi5Q5aQ!#^},c!#^}-!#^z%c!#=9+pp+01_!~}2!$BxIbO2O2S62!$Bx+63!u9&!#<|,4sQ!$;}0cO2!$;z3!t`5!$;z65{O2S64Q!$;u'`O2S65!#>j7!%Qz0!$;n+2J!w0$6!wN&6!}c-!#`}B!#>N,!$9?C!#_XZ60!#_X:5B!#]zZ!u>3!#]i'6!z6'!$&&'4O2S66Q1Df4f!${m$!#:b%SQ1_f4Q5EO2S67!#E0'67!#oo$!#:QK!s+$!$2L3!xm,!{G13!xz764Q65!#]p$F2Zi!s<$F!#6&+fLO6Q3Pei2G3Ap!$3-$GQ3RQ3\Q3_!#:W&g!#^63gO!$ks-iO1S68O2S69!#^6BgQ68!#^6%!sX%:!#^6n!sy%;!#:rB69!#^6@g!#=,'68!#=,$6<!uO:!uF$6:!#=,k6;!#=,H6<!#=,Bg!#xj8!%^{,!#:62!%<y0a!~B$1S6=Q1>Q39!$7<$YC!%3E%Yc!#5+$1Q1BO4i2H1i!|O$H!#_#+C!#:{5D!tO,!#:{B!}9,!#KL1XQ49!$'hC!#KD2!s<-4=f5!#x\+!s2/!$]0-!sm65Q57!sW1f5!sU1Y!t$=!#yla!#[i/hQ12!#yo$1O2S6!$DK&S6?!#L%B!#MWH6>O3Q4@!#>5&!$]u&3iO1O2!tS,!s6%O3S6!#my&S6A!#Vq\!#?hH6@O3S6B!#X7:!$gP$!#8LZ!#?~3!s%'66!%I='f2!#]O$_!$\%%6!%I%$f7!#Kj'1_!#8`'!#@S+5G!#VNV?!#@^+:!%Ge%cO1Q2B!%Gc5c!}h'!|s/FfJf_!#^61!#x==!~}-!#>E,!t61b!t6'EO!#xZ1!%ku,!#x[C!~:9!$SL$fO2S6FQ55!#xV0!sM+6F!#W/+!#xi=!}K+!~^15ef8!}\-8!~^L8!#yH%8O2!s^1f3!sV0!sL%7O2!sJ0!~lR!#AJZB!#y|Q!#3:D!~2-!$Nf$!|l`Ai2I4__x!sL%Ii2J4__x!#`Z$JQ!y><!#yP/1_!$NH&!#Br&AQ1B!&:N$!}\'3!&;:$_f7!wv$!$O2,6O2Q1Df6f7!#C;,1_f4!#K&-!}u&_f6Q1aO2S6G!#CN+G!#CN$4!#CN5!~4OA!s+$I!s+$Jf0!~=4!#WU:!~>02fFfJp+01^O<!~C0!#zr'Q3Qei2K3Ap!ww%KQ3RQ3]Q3^g01[Cp+01ep!%8e$SQ3Tp+01`f}!#M67a!#M65a!$G%,p!%>g$!tV0!#M643H!#Ls'!#LpEaO!#Lp4!tB5!$al7TO2S6H!#Lp+^O2S6I!#Lp0g01\bS6J!%C`%aO1!tn-!#o1$!zB%!yT$3H!#]5$Df0Q5tO2O2g01^!wg%f1g01_MS6K!sS&4h!#R%$LQ1Df1Q1_Q4hQ5sO2S6MO2S6NO2Q1@Q!sF11JO2S6O!#P<$Pg01`4S6QQ6LQ6N!sQ3>f0!to$5Q1JO1S6RO2S6S!tb$`]S6TQ6LO1Q2l!|U'D!sY0D!s=&6T!$OP$0O2O1i2L1y!sH$L!sN%S6Uf1f!$Bn%f1O2Q6MQ6Sg01a;!}a7_!t20!s19_!sS&!sz$g01a!#8n%g01bDQ1_!t[&4O2i2M1m!s]$M!wQ&4hQ4h!#J`%4hO2Q5sQ6Rg01bh!#Hn%!t&&;Q2;!tO:2m!$E5&!zE&!sI'UQ1JQ3fO<OBS6VO<O6f0O4Q!wN$cMS6WQ2?O1S6X!z]%Q2@O2S6YQ6W!#;g/d!#Bu$ZO1S6[!sQ';Q6Z!s>%\g01d2S6]!~6&LO2S6^Q4x!sQ&!s7%_!s4'G!}S%1L!#3u2S6`g01dcS6aQ1JQ1lO2S6bQ!&-J%!y^$c!sk'l!#L>$1BQ1m!sl3!$uL'!sY$eQ2ag01eKS6f!s}%f!{o%000i2N2H!#_]$NS6gQ!sS$!sd'!s~/!sF$hQ!tg&KO2S6iQ!t\,K!t\,L!t\3j!s|&!tL&K!tL,!tF'k!sH'_!t>1lQ!vq%h!v`&m!#3K+hO2Q!vp2j!vp8n!#sN'!#xH3!$9A$u!#KU6!$uR4O3S6o!#?u8!#@%0!$E-,!%%A-!s22!#?n01Q4o!$#qz!#Ii/5O2S6p!$kl36O2S6q!u[%r!#o=T!t0$6rQ3gO3O!#q&~!#q&$6q!tkH6q!$jZ1!#q&B4Z!s@<\!#CD;q!s@;!uVW6p!wC[pQ5;!wC0!#}I89O6O7!s$&!#}<gi2O4__p!%'V$O!|z<!#<-%u!#<[+4v!#_b&!#_X&!#g'%}f6Q4}f7Q4}f8Q4}!sb%!sF%Q1D!#NL%Q4!&@Q$2f9!s-%!#_gM!#}i/!s+$Of0!t8+!$>Z+;!t?%;Q1|!#E-'!sH$!&;j&!sH,22!sH1!#t/'!sH,6O!#bJ+!#Ct+!t2,!#Ni-!#N^1lO!%rs'!s$'!t6'O!tz4t!sE,!&T0%!s@'p!s_-3A!s?,!%h;'2FR!vi&+01k!#ij,!#C1&f;f9p+01g!$$b&i2P6__sat!#]J$Pi2Q!s6%!#v1$Qi2R!s6%!y{%Ri2S!s6%!#Ce$Si2T!s6%!#c0$Ti2U!s6%!#R>$Ui2V5cstr!z\%Vi2W4cstr!s4$Wi2X3Hx!sA%XO3i2Y2Hx!zG$Y!#>>%!#D4'`O1Q3SQ5sO3eQ6HQ6IO6!$%f6;!$2'=!#Py$p!#7o/!$VCO!#Zkg3{!#Zk14?!#~6$6s!#bA'!t3&!#6I@{Q3sQ!s[+!#~+c1C!#Nh+1!$Qk$_!%,]$O3Q1Af2Q6C!#}nK!#MO$bO!#MO&6EfEfI!#KN>9!#Hq'g01eoS6tQ18f0O2S6u!#@&$6u!#H4%2;f1!|['!%co/g!%co9!ud$>!t2,3HQ!s{-!#JT$f2f1fCf1Q!#JK,Q!tS%1O2S6vO2S6w!sY$vQ!#JL$x!#5U%!s<+!#JB%yQ6QQ6wQ6x!sB-SO2Q6TQ6wO!#Iv>6U!sS$v!#kW&v!#IT&Q!#F{-yQ6XQ6YQ6[Q6\Q6^Q6`Q6bQ6dQ6gQ6hQ6iQ6jQ6kQ6lQ6mQ6n!xW0!#A<,!$1lD!#@?WG!$14/!sSB?!#;K+4G!#?h~!#?h-!$q9+!tkACQ30!#ZY8!tIW{!v6Z3{Q5x!v6-!~Je!#9r$_f0!%8a$6z!%VC$!#R$%6zQ!&,6%!#=v/!$yo,!~w%Q1Df3Q5CO!$1gK!#:6%!$r~'!|o%;O2!#V=+!#:>%!#31-P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$XO!#cs&!#9>'!#9$$O;Q!%oU$!%oH+!s5%K!&Bp0!#x/-!s=-!s]$!&:$<aO!&6:56=!#5c%aO!&2l:!s@%!&0L$6=O!#>c,!u<&6f|Q5KQ!$r<$^e!#c4$!s$'!s@+!%sy$!%i-&!%hy16ei2Z3HGR!sw$Zi2[3_H!t+%[!#U3$n20110!s#$12!s/&i2\1H!sK$\i2]3_H!%\t$]!sX=!sS'^3_H!s3%^!sSE_2_!t4%_!sR?2!sR$`2M!y'%`i2a3Hol!s_$ai2b3Hao!s3$b!sl+0!t@;c4Eout!s4$c!sTEd3Ei!%H9$d!sSEe2Lh!s2$e!uoEf2Lp!s2$f!sREg2Lw!s2$g!vCEh3HI!%26$hi2i4HOUT!s4$i!u5Ej5Hstr!#[$$j!tdEk3HPB!s3$k!sSEl3HHD!s3$l!sSEm3HPV!s3$m!sSEn2HW!s2$n!sREo2HS!s2$o!sREp3Hs!wh%p!w<Eq2HC!sR$qi2r2H!#^^$r!w9Es2Z!zw%s!sRC!s+$F!sxEt2Zs!s2$t!sREu2C!zn%u!sREv2C!v+%v!vYEw2C!zn%w!vXEx2Ev!sR$xi2y2H!$$F$yi2z2H!#4_$zi2{2v'!s2${i2|1!sU%|!s+$Hi2}2s!~+%}i2~2hd!s2$~i302p!sP$30i311!t^$3!#4r$Mi322m!s2$32o").
Qed.

Lemma RZ_st_head : forall m1 m w pv hd st i v v',
  RZ m1 m w pv hd st -> 0 <= i < hs -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  RZ m1 (wbytes m (zw (HD + 2 * i)) (Z_to_le_bytes 2 v)) w pv (arr_set hd i v') st.
Proof using HKF HL HRL.
  intros m1 m w pv hd st i v v' HR Hi Ev.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  mappedF 4%nat M4. pose proof HM as (_ & _ & _ & _ & HGR).
  unfold RZ. rewrite arr_len_set.
  split; [apartF 2%nat 4%nat Ap2; apply cells_write_other; rewrite ?length_Z_to_le_bytes; try lia; exact Cw|].
  split; [apartF 3%nat 4%nat Ap3; apply cells_write_other; rewrite ?length_Z_to_le_bytes; try lia; exact Cp|].
  split; [rewrite <- (arr_len_set hd i v'); apply cells16_set; try lia; try exact Ch; try exact Ev|].
  split; [apartF 4%nat 6%nat Ap5; apply zsl_scalars_frame; rewrite ?length_Z_to_le_bytes; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 4%nat 8%nat Ap8; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; rewrite ?length_Z_to_le_bytes; try lia; exact Zi|].
  split; [apartF 4%nat 7%nat Ap6; unfold zsl_outA in *; apply cells_write_other; rewrite ?length_Z_to_le_bytes; try lia; exact Zo|].
  split; [| unfold CST in *; rewrite arr_len_set; exact HC].
  apply RZmisc_st; rewrite ?length_Z_to_le_bytes; [exact HM | lia | lia | intros x Hx; apply in_GDo; lia | lia | intros x Hx; apply HGR; apply M4; lia].
Qed.

(* [comment removed for export] *)
Lemma RZ_st_strm : forall m1 m w pv hd st st' (o : Z) (n : nat) v,
  RZ m1 m w pv hd st ->
  zsl_scalars DPImg.psegs (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) strm zp S st' ->
  cs_input st' = cs_input st -> cs_out_rev st' = cs_out_rev st ->
  Z.of_nat (length (cs_out_rev st')) + cs_avail_out st' = OLEN0 + AV0 -> 0 <= cs_avail_out st' ->
  0 <= o -> o + Z.of_nat n <= 112 ->
  RZ m1 (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) w pv hd st'.
Proof using HKF HL HRL.
  intros m1 m w pv hd st st' o n v HR Hz' Ein' Eor' Esum' Hao' Ho0 Ho1.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  mappedF 6%nat M6. pose proof HM as (_ & _ & _ & _ & HGR).
  unfold RZ.
  split; [apartF 2%nat 6%nat Ap2; apply cells_write_other; rewrite ?length_Z_to_le_bytes; try lia; exact Cw|].
  split; [apartF 3%nat 6%nat Ap3; apply cells_write_other; rewrite ?length_Z_to_le_bytes; try lia; exact Cp|].
  split; [apartF 4%nat 6%nat Ap4; apply cells_write_other; rewrite ?length_Z_to_le_bytes; try lia; exact Ch|].
  split; [exact Hz'|].
  split; [apartF 6%nat 8%nat Ap8; unfold zsl_input in *; rewrite Ein', Ein in *; apply cells_write_other; rewrite ?length_Z_to_le_bytes; try lia; exact Zi|].
  split; [apartF 6%nat 7%nat Ap6; unfold zsl_outA, cs_output in *; rewrite Eor'; apply cells_write_other; rewrite ?length_Z_to_le_bytes; try lia; exact Zo|].
  split; [eapply RZmisc_eqo; [| exact Eor'];
          apply RZmisc_st; rewrite ?length_Z_to_le_bytes; [exact HM | lia | lia | intros x Hx; apply in_GDo; lia | lia | intros x Hx; apply HGR; apply M6; lia]|].
  unfold CST. rewrite Eor' in Esum'. rewrite Ein', Eor'. repeat (split; [first [assumption | lia]|]). lia.
Qed.

Lemma BR_st_strm : forall m X (o : Z) (n : nat) v,
  BRm m X -> 0 <= o -> o + Z.of_nat n <= 112 ->
  BRm (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) X.
Proof using HL.
  intros m X o n v HB Ho0 Ho1.
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply BR_st_far; rewrite ?length_Z_to_le_bytes; [exact HB | lia | lia | apartF 1%nat 6%nat A; lia | apartF 5%nat 6%nat A; lia | intros x Hx; apply in_Fd; lia].
Qed.

Lemma BR_st_prev : forall m X i v,
  BRm m X -> 0 <= i < ws -> BRm (wbytes m (zw (PV + 2 * i)) (Z_to_le_bytes 2 v)) X.
Proof using HL.
  intros m X i v HB Hi.
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply BR_st_far; rewrite ?length_Z_to_le_bytes; [exact HB | lia | lia | apartF 1%nat 3%nat A; lia | apartF 3%nat 5%nat A; lia | intros x Hx; apply in_Fd; lia].
Qed.

Lemma BR_st_head : forall m X i v,
  BRm m X -> 0 <= i < hs -> BRm (wbytes m (zw (HD + 2 * i)) (Z_to_le_bytes 2 v)) X.
Proof using HL.
  intros m X i v HB Hi.
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply BR_st_far; rewrite ?length_Z_to_le_bytes; [exact HB | lia | lia | apartF 1%nat 4%nat A; lia | apartF 4%nat 5%nat A; lia | intros x Hx; apply in_Fd; lia].
Qed.

Lemma BR_st_frame : forall m X (b : Z) bs,
  BRm m X -> sp - K <= b -> b + Z.of_nat (length bs) <= sp ->
  BRm (wbytes m (zw b) bs) X.
Proof using HL.
  intros m X b bs HB Hb0 Hb1.
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply BR_st_far; [exact HB | lia | lia | apartF 0%nat 1%nat A; lia | apartF 0%nat 5%nat A; lia | intros x Hx; apply in_Fd; lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac other9 A :=
  apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.

Local Ltac scalar_head UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof BRH_d as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6p_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6p_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6p_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9 D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia); [exact G | intros x Hx; apply HFS_d; cbn in Hx; unfold ds6p_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_ins_h : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 v)) (set_ins_h s v).
Proof using HL. scalar_head (dsl_upd_ins_h DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_block_start : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 152)) (Z_to_le_bytes 8 v)) (set_block_start s v).
Proof. scalar_head (dsl_upd_block_start DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_match_length : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 160)) (Z_to_le_bytes 4 v)) (set_match_length s v).
Proof. scalar_head (dsl_upd_match_length DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_strstart : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 172)) (Z_to_le_bytes 4 v)) (set_strstart s v).
Proof using HL. scalar_head (dsl_upd_strstart DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_lookahead : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 180)) (Z_to_le_bytes 4 v)) (set_lookahead s v).
Proof using HL. scalar_head (dsl_upd_lookahead DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_insert : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5932)) (Z_to_le_bytes 4 v)) (set_insert s v).
Proof using HL. scalar_head (dsl_upd_insert DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_prev_length : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 184)) (Z_to_le_bytes 4 v)) (set_prev_length s v).
Proof. scalar_head (dsl_upd_prev_length DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_prev_match : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 164)) (Z_to_le_bytes 4 v)) (set_prev_match s v).
Proof. scalar_head (dsl_upd_prev_match DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_match_available : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 168)) (Z_to_le_bytes 4 v)) (set_match_available s v).
Proof. scalar_head (dsl_upd_match_available DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_sym_next' : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5900)) (Z_to_le_bytes 4 v)) (set_sym_next s v).
Proof using HL. intros m s v HB. apply (BR_st_sym_next DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc Fd mem S p PBL BRH_d HFS_d). exact HB. Qed.
Lemma BR_st_pending' : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 40)) (Z_to_le_bytes 8 v)) (set_pending s v).
Proof using HL. intros m s v HB. apply (BR_st_pending DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc Fd mem S p PBL BRH_d). exact HB. Qed.

Lemma dsR_upd_pending_out : forall m0 S0 p0 s v,
  ds6p_scalars m0 S0 p0 s -> 0 <= S0 -> S0 + ds6p_SIZE <= 2 ^ 64 ->
  ds6p_scalars (wbytes m0 (zw (S0 + 32)) (Z_to_le_bytes 8 (p_pending_buf p0 + v))) S0 p0 (set_pending_out s v).
Proof.
  intros m0 S0 p0 s v H HS0 HS1. unfold ds6p_scalars in *.
  pose proof (fields_write_field DPImg.psegs m0 S0 _ _ ds6p_SIZE 4 32 8%nat (p_pending_buf p0 + v) H eq_refl
                ltac:(vm_compute; reflexivity) ds6p_layout_within HS0 HS1) as H'.
  replace (ds6p_vals (set_pending_out s v) p0 S0) with (list_upd (ds6p_vals s p0 S0) 4 (p_pending_buf p0 + v)) by (destruct s; reflexivity).
  exact H'.
Qed.

Lemma BR_st_pending_out : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 32)) (Z_to_le_bytes 8 (PB + v))) (set_pending_out s v).
Proof. scalar_head dsR_upd_pending_out. Qed.

(* [comment removed for export] *)
Lemma BR_st_fc' : forall m s t i v,
  BRm m s -> 0 <= i < tsize t ->
  BRm (wbytes m (zw (S + toff t + 4 * i)) (Z_to_le_bytes 2 v)) (set_tree_fc s t (arr_set (tree_fc s t) i (wrap16 v))).
Proof using HL. intros m s t i v HB Hi. apply (BR_st_fc DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc Fd mem S p PBL BRH_d HFS_d); assumption. Qed.

Lemma BR_st_pb' : forall m s (a i c : Z),
  BRm m s -> a = PB + i -> 0 <= i < PBL ->
  BRm (wbytes m (zw a) (Z_to_le_bytes 1 c)) (set_pending_buf s (arr_set (ds_pending_buf s) i (wrap8 c))).
Proof using HL. intros m s a i c HB Ha Hi. apply (BR_st_pb DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc Fd mem S p PBL BRH_d); assumption. Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac di_scalar BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply RZ_st_S; [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia] | dsred; exact HS3 ] ].

(* [comment removed for export] *)
Lemma DI_st_ins_h : forall m1 m X v a, DI m1 m X -> a = S + 128 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_ins_h X v).
Proof using HKF HL HRL. di_scalar BR_st_ins_h. Qed.
Lemma DI_st_block_start : forall m1 m X v a, DI m1 m X -> a = S + 152 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_block_start X v).
Proof. di_scalar BR_st_block_start. Qed.
Lemma DI_st_match_length : forall m1 m X v a, DI m1 m X -> a = S + 160 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_match_length X v).
Proof. di_scalar BR_st_match_length. Qed.
Lemma DI_st_strstart : forall m1 m X v a, DI m1 m X -> a = S + 172 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_strstart X v).
Proof using HKF HL HRL. di_scalar BR_st_strstart. Qed.
Lemma DI_st_lookahead : forall m1 m X v a, DI m1 m X -> a = S + 180 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_lookahead X v).
Proof using HKF HL HRL. di_scalar BR_st_lookahead. Qed.
Lemma DI_st_insert : forall m1 m X v a, DI m1 m X -> a = S + 5932 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_insert X v).
Proof using HKF HL HRL. di_scalar BR_st_insert. Qed.
Lemma DI_st_prev_length : forall m1 m X v a, DI m1 m X -> a = S + 184 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_prev_length X v).
Proof. di_scalar BR_st_prev_length. Qed.
Lemma DI_st_prev_match : forall m1 m X v a, DI m1 m X -> a = S + 164 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_prev_match X v).
Proof. di_scalar BR_st_prev_match. Qed.
Lemma DI_st_match_available : forall m1 m X v a, DI m1 m X -> a = S + 168 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_match_available X v).
Proof. di_scalar BR_st_match_available. Qed.
Lemma DI_st_sym_next : forall m1 m X v a, DI m1 m X -> a = S + 5900 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_sym_next X v).
Proof using HKF HL HRL. di_scalar BR_st_sym_next'. Qed.
Lemma DI_st_pending : forall m1 m X v a, DI m1 m X -> a = S + 40 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_pending X v).
Proof using HKF HL HRL. di_scalar BR_st_pending'. Qed.
Lemma DI_st_pending_out' : forall m1 m X v a, DI m1 m X -> a = S + 32 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 (PB + v))) (set_pending_out X v).
Proof. di_scalar BR_st_pending_out. Qed.
Lemma DI_st_pending_out : forall m1 m X v a pv, DI m1 m X -> a = S + 32 -> pv = PB + v ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 pv)) (set_pending_out X v).
Proof. intros m1 m X v a pv HDI Ha ->. apply DI_st_pending_out'; assumption. Qed.

Lemma DI_st_pb : forall m1 m X a i c c', DI m1 m X -> a = PB + i -> 0 <= i < PBL -> c' mod 2 ^ 8 = c mod 2 ^ 8 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 1 c)) (set_pending_buf X (arr_set (ds_pending_buf X) i (wrap8 c'))).
Proof using HKF HL HRL.
  intros m1 m X a i c c' (HB & HR & HS3) Ha Hi Ec.
  rewrite (Z_to_le_bytes_mod_eq 1 c c') by (change (2 ^ (8 * Z.of_nat 1)) with (2 ^ 8); symmetry; exact Ec).
  split; [apply BR_st_pb'; assumption|].
  split; [dsred; subst a; eapply RZ_st_PB; [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia] | dsred; exact HS3].
Qed.

Lemma DI_st_fc : forall m1 m X a t i v v', DI m1 m X -> a = S + toff t + 4 * i -> 0 <= i < tsize t -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 2 v)) (set_tree_fc X t (arr_set (tree_fc X t) i (wrap16 v'))).
Proof using HKF HL HRL.
  intros m1 m X a t i v v' (HB & HR & HS3) Ha Hi Ev.
  rewrite (Z_to_le_bytes_mod_eq 2 v v') by (change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); symmetry; exact Ev).
  subst a. pose proof (toff_tsize t) as Ht.
  split; [apply BR_st_fc'; assumption|].
  split; [| destruct t; dsred; exact HS3].
  replace (ds_window (set_tree_fc X t (arr_set (tree_fc X t) i (wrap16 v')))) with (ds_window X) by (destruct t; reflexivity).
  replace (ds_prev (set_tree_fc X t (arr_set (tree_fc X t) i (wrap16 v')))) with (ds_prev X) by (destruct t; reflexivity).
  replace (ds_head (set_tree_fc X t (arr_set (tree_fc X t) i (wrap16 v')))) with (ds_head X) by (destruct t; reflexivity).
  replace (ds_strm (set_tree_fc X t (arr_set (tree_fc X t) i (wrap16 v')))) with (ds_strm X) by (destruct t; reflexivity).
  eapply RZ_st_S; [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia].
Qed.

Lemma DI_st_prev : forall m1 m X a i v v', DI m1 m X -> a = PV + 2 * i -> 0 <= i < ws -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 2 v)) (set_prev X (arr_set (ds_prev X) i v')).
Proof using HKF HL HRL.
  intros m1 m X a i v v' (HB & HR & HS3) -> Hi Ev.
  split; [apply BR_st_prev; assumption|].
  split; [dsred; apply RZ_st_prev; assumption | dsred; exact HS3].
Qed.

Lemma DI_st_head : forall m1 m X a i v v', DI m1 m X -> a = HD + 2 * i -> 0 <= i < hs -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 2 v)) (set_head X (arr_set (ds_head X) i v')).
Proof using HKF HL HRL.
  intros m1 m X a i v v' (HB & HR & HS3) -> Hi Ev.
  split; [apply BR_st_head; assumption|].
  split; [dsred; apply RZ_st_head; assumption | dsred; exact HS3].
Qed.

Lemma DI_st_frame : forall m1 m X (a : Z) bs, DI m1 m X -> sp - K <= a -> a + Z.of_nat (length bs) <= sp - FR ->
  DI m1 (wbytes m (zw a) bs) X.
Proof using HKF HL HRL.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  split; [apply BR_st_frame; [exact HB | lia | lia]|].
  split; [apply RZ_st_frame; assumption | exact HS3].
Qed.

Lemma BR_set_strm' : forall m X c, BRm m X -> BRm m (set_strm X c).
Proof using . intros m X c H. exact H. Qed.

(* [comment removed for export] *)
Lemma DI_st_strm : forall m1 m X st' (o : Z) (n : nat) v,
  DI m1 m X ->
  zsl_scalars DPImg.psegs (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) strm zp S st' ->
  cs_input st' = cs_input (ds_strm X) -> cs_out_rev st' = cs_out_rev (ds_strm X) ->
  Z.of_nat (length (cs_out_rev st')) + cs_avail_out st' = OLEN0 + AV0 -> 0 <= cs_avail_out st' ->
  0 <= o -> o + Z.of_nat n <= 112 ->
  DI m1 (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) (set_strm X st').
Proof using HKF HL HRL.
  intros m1 m X st' o n v (HB & HR & HS3) Hz Ein Eor Esum Hao Ho0 Ho1.
  split; [apply BR_set_strm'; apply BR_st_strm; [exact HB | lia | lia]|].
  split; [dsred; eapply RZ_st_strm; eassumption | dsred; exact HS3].
Qed.


(* [comment removed for export] *)
Lemma DI_eqst : forall m1 m s1 s2, DI m1 m s1 -> s1 = s2 -> DI m1 m s2.
Proof using . intros m1 m s1 s2 H <-. exact H. Qed.

End Walk.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Glue.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z).
(* [comment removed for export] *)
Hypothesis MEMCPY : memcpy_run6p.
Hypothesis TFBITS : tr_flush_bits_run6p.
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
Local Abbreviation DI := (DI ROM mem S p zp ds sp K FR).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (Fd S p zp ds sp K) mem S p PBL).   (* [comment removed for export] *)
Local Abbreviation Fd := (Fd S p zp ds sp K).
Local Abbreviation GD := (GD S p zp ds sp K FR).
Local Abbreviation GDo := (GDo S p zp ds sp K FR).
Local Abbreviation RZ := (RZ ROM mem S p zp ds sp K FR).
Local Abbreviation RZmisc := (RZmisc ROM mem S p zp ds sp K FR).
Local Abbreviation CST := (CST ds).

Let HL : ZRH6p K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.
Let HKF : 0 <= FR <= K := dsh_K _ _ _ _ _ _ _ _ _ _ _ HH.

Let GDI : forall x, in_franges GD x -> IMG6P_LO <= x < IMG6P_HI -> False := GD_img _ _ _ _ _ _ _ _ _ _ _ HH.
Let GDoI : forall st x, in_franges (GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 -> IMG6P_LO <= x < IMG6P_HI -> False
  := GDo_img _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, dsl_SIZE, zsl_SIZE in H.
Local Ltac mappedF i H :=
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH i ltac:(lia)) as H; unfold ZRF in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, dsl_SIZE, zsl_SIZE in H.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma RZ_agree : forall m1 m m' w pv hd st (Fc : franges),
  RZ m1 m w pv hd st -> agree_out Fc m m' ->
  (forall x, in_franges Fc x -> in_franges (GDo st) x) ->
  (forall x : word, in_franges Fc (bv_unsigned x) -> m x <> None) ->
  disj_franges Fc W (2 * ws) -> disj_franges Fc PV (2 * ws) -> disj_franges Fc HD (2 * hs) ->
  disj_franges Fc strm 112 -> disj_franges Fc INP ILEN -> disj_franges Fc OUTB (OLEN0 + AV0) ->
  (forall x, m x <> None -> m' x <> None) ->
  RZ m1 m' w pv hd st.
Proof using GDoI HRL.
  intros m1 m m' w pv hd st Fc HR Hag HG HM DW DP DH DS DI DO HGR'.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  unfold RZ.
  split; [eapply cells_agree_out; [exact Hag | rewrite Lw; intros x Hx; apply DW; lia | cbn; lia | lia | rewrite Lw; lia | exact Cw]|].
  split; [eapply cells_agree_out; [exact Hag | rewrite Lp; exact DP | cbn; lia | lia | rewrite Lp; lia | exact Cp]|].
  split; [eapply cells_agree_out; [exact Hag | rewrite Lh; exact DH | cbn; lia | lia | rewrite Lh; lia | exact Ch]|].
  split; [eapply zsl_scalars_agree; [exact Zs | exact Hag | unfold zsl_SIZE; exact DS | lia | unfold zsl_SIZE; lia]|].
  split; [eapply zsl_input_agree; [exact Zi | exact Hag | rewrite Ein; exact DI | lia | rewrite Ein; lia]|].
  split.
  { unfold zsl_outA in *. eapply cells_agree_out; [exact Hag | intros x Hx; apply DO; lia | cbn; lia | lia | lia | exact Zo]. }
  split; [| exact HC].
  unfold RZmisc. split; [split; [exact (trees_rod_clear_agree R6p Fc m m' (proj1 HRC) Hag HM) | exact (got_agree Fc m m' (proj2 HRC) Hag HM)]|].
  split; [exact (rom_agree ROM Fc m m' HRL HRD Hag ltac:(intros x Hx; exact (GDoI st x (HG x Hx) ltac:(lia))))|].
  split; [eapply agree_out_trans; [exact HAG | eapply agree_out_weaken; [exact Hag | exact HG]]|].
  split; [intros x Hx; apply HGR'; apply MF; exact Hx|].
  intros x Hx. apply HGR'. apply HGR. exact Hx.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition Fbits : franges := [(S, ds6p_SIZE); (PB, PBL)].

Lemma call_bits : forall regs m1 m X (ra' : word),
  DI m1 m X -> ret_ok ra' -> BINV PBL X -> ds_pending (tr_flush_bits X) <= PBL ->
  getr regs 10 = zw S -> getr regs 1 = ra' ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f__tr_flush_bits) : word) m s6p_rom) (mkst R ra' m' s6p_rom)
    /\ DI m1 m' (tr_flush_bits X)
    /\ (forall r : reg, reg_in r FB_CLOB = false -> getr R r = getr regs r)
    /\ agree_out Fbits m m'.
Proof using GDoI HRL TFBITS.
  intros regs m1 m X ra' HDI Hret HBI Hroom P10 P1.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  assert (HLc : BRH Fbits S p PBL).
  { pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (Ap1 & Ap2 & Ap3 & _). unfold BRH, Fbits.
    split; [exact Ap1|]. split; [exact Ap2|]. split; [exact Ap3|]. unfold ds6p_SIZE, dsl_SIZE.
    split; [apply sub_franges_here; lia|]. split; [apply sub_franges_here; lia|]. split; [apply sub_franges_here; lia|].
    apply sub_franges_later; apply sub_franges_here; lia. }
  destruct (TFBITS Fbits m m S p PBL X ra' regs HLc Hret (BR_self DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc _ Fbits _ _ _ _ _ _ HB) HBI Hroom P10 P1)
    as (R & m' & Hms & HB' & Hfr). unfold A6P_TR_FLUSH_BITS in Hms. symex_pc_lit_in Hms.
  destruct (BR_back DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc Fd Fbits mem S p PBL m m' X _ HB HB') as [HB2 Hag].
  { unfold Fbits. intros x [Hx|[Hx|[]]]; cbn in Hx; apply in_Fd; unfold ds6p_SIZE, dsl_SIZE in Hx; lia. }
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & _ & _ & HGR').
  exists R, m'. split; [exact Hms|]. split; [| split; [exact Hfr | exact Hag]].
  pose proof (tr_flush_bits_nobits X) as En. unfold ds_nobits, ds_sizes in En.
  injection En as Ew Ep Eh Est Esz1 Esz2 Esz3 _ _.
  split; [exact HB2|]. split; [| rewrite Esz1, Esz2, Esz3; exact (conj Ews (conj Ehs Elbs))].
  rewrite Ew, Ep, Eh, Est.
  eapply (RZ_agree m1 m m' _ _ _ _ Fbits HR Hag); try exact HGR'.
  - unfold Fbits. intros x [Hx|[Hx|[]]]; cbn in Hx; apply in_GDo; unfold ds6p_SIZE, dsl_SIZE in Hx; lia.
  - unfold Fbits. intros x [Hx|[Hx|[]]]; cbn in Hx; [apply MS; exact Hx | apply MP; exact Hx].
  - apartF 1%nat 2%nat Ap12. apartF 2%nat 5%nat Ap25. unfold Fbits, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
  - apartF 1%nat 3%nat Ap13. apartF 3%nat 5%nat Ap35. unfold Fbits, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
  - apartF 1%nat 4%nat Ap14. apartF 4%nat 5%nat Ap45. unfold Fbits, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
  - apartF 1%nat 6%nat Ap16. apartF 5%nat 6%nat Ap56. unfold Fbits, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
  - apartF 1%nat 8%nat Ap18. apartF 5%nat 8%nat Ap58. unfold Fbits, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
  - apartF 1%nat 7%nat Ap17. apartF 5%nat 7%nat Ap57. unfold Fbits, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fbytes_nth_mod : forall f k a j, (j < k)%nat -> bnth (fbytes f a k) j = (f (a + Z.of_nat j)) mod 2 ^ 8.
Proof using .
  induction k as [|k IH]; intros a j Hj; [lia|].
  destruct j as [|j].
  - cbn [fbytes bnth nth]. unfold bnth. cbn [nth]. rewrite Z_to_bv_unsigned. unfold bv_wrap.
    change (2 ^ Z.of_N 8) with (2 ^ 8). rewrite Z.add_0_r. reflexivity.
  - cbn [fbytes]. unfold bnth. cbn [nth]. fold (bnth (fbytes f (a + 1) k) j).
    rewrite IH by lia. f_equal. f_equal. lia.
Qed.

Lemma cs_output_emit : forall st l, cs_output (cs_emit st l) = cs_output st ++ l.
Proof using .
  intros st l. unfold cs_output, cs_emit. destruct st; cbn -[rev_append].
  rewrite !List.rev_append_rev, !app_nil_r, rev_app_distr, rev_involutive. reflexivity.
Qed.

Lemma length_cs_output : forall st, length (cs_output st) = length (cs_out_rev st).
Proof. intros st. unfold cs_output. rewrite List.rev_append_rev, app_nil_r, length_rev. reflexivity. Qed.

(* [comment removed for export] *)
Lemma DI_out_write : forall m1 m X bs,
  DI m1 m X ->
  Z.of_nat (length bs) <= cs_avail_out (ds_strm X) ->
  let st := ds_strm X in
  let M' := wbytes m (zw (OUTB + Z.of_nat (length (cs_out_rev st)))) bs in
  BRm M' X
  /\ cells DPImg.psegs M' W 1 1 (arr_len (ds_window X)) (arr_get (ds_window X))
  /\ cells DPImg.psegs M' PV 2 2 (arr_len (ds_prev X)) (arr_get (ds_prev X))
  /\ cells DPImg.psegs M' HD 2 2 (arr_len (ds_head X)) (arr_get (ds_head X))
  /\ zsl_scalars DPImg.psegs M' strm zp S st /\ zsl_input DPImg.psegs M' zp st /\ zsl_outA M' zp st
  /\ (forall st', Z.of_nat (length (cs_out_rev st')) = Z.of_nat (length (cs_out_rev st)) + Z.of_nat (length bs) -> RZmisc m1 M' st')
  /\ RZmisc M' M' st.
Proof using HL HRL.
  intros m1 m X bs (HB & HR & HS3) Hlen.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HM as (HRC & HRD & HAG & MF & HGR). mappedF 7%nat M7.
  set (olen := Z.of_nat (length (cs_out_rev (ds_strm X)))) in *. cbv zeta.
  split.
  { apply (BR_st_far _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | lia | lia | apartF 1%nat 7%nat A; lia | apartF 5%nat 7%nat A; lia | intros x Hx; apply in_Fd; lia]. }
  split; [apartF 2%nat 7%nat A; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 3%nat 7%nat A; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 4%nat 7%nat A; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 6%nat 7%nat A; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 7%nat 8%nat A; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [unfold zsl_outA in *; apply cells_write_other; try lia; exact Zo|].
  split.
  { intros st' Eol'.
    apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); [ | lia | lia | intros x Hx; apply in_GDo; lia | lia | intros x Hx; apply HGR; apply M7; lia].
    eapply RZmisc_mono; [exact HM | lia]. }
  unfold RZmisc.
  split; [split; [apply (trees_rod_clear_wr R6p _ _ (proj1 HRC)) | apply (rom_clear_wr _ _ _ _ (proj2 HRC))];
         (apply wr_ok_wbytes; [apply wr_ok_refl | intros x Hx; apply HGR; apply M7; lia | lia | lia])|].
  split.
  { refine (rom_agree ROM [(OUTB + olen, Z.of_nat (length bs))] m _ HRL HRD _ _).
    - apply agree_out_wbytes; try lia; [apply agree_out_refl | apply sub_franges_here; lia].
    - intros x Hx. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x). unfold ZRF. cbn [in_franges]. lia. }
  split; [apply agree_out_refl|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.

(* [comment removed for export] *)
Lemma DI_out_self : forall m1 m X bs,
  DI m1 m X ->
  Z.of_nat (length bs) <= cs_avail_out (ds_strm X) ->
  let M' := wbytes m (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))) bs in
  DI M' M' X.
Proof using HL HRL.
  intros m1 m X bs HDI Hlen. pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & HC) & HS3).
  destruct (DI_out_write m1 m X bs HDI Hlen) as (HB & Cw & Cp & Ch & Zs & Zi & Zo & _ & HMs). cbv zeta.
  split; [exact HB|]. split; [| exact HS3]. unfold RZ.
  repeat (split; [assumption|]). exact HC.
Qed.

Lemma fp_finish : forall m1 m X (n : nat) (vtot : Z),
  DI m1 m X ->
  let len := Z.of_nat n in
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let l := arr_slice (ds_pending_buf X) (ds_pending_out X) len in
  let M0 := wbytes m (zw (OUTB + olen)) (fbytes (arr_get (ds_pending_buf X)) (ds_pending_out X) n) in
  let M1 := wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len)) in
  let M2 := wbytes M1 (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)) in
  let M3 := wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 vtot) in
  let M4 := wbytes M3 (zw (S + 32)) (Z_to_le_bytes 8 (PB + ds_pending_out X + len)) in
  let M5 := wbytes M4 (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending X - len)) in
  let M6 := if ds_pending X - len =? 0 then wbytes M5 (zw (S + 32)) (Z_to_le_bytes 8 PB) else M5 in
  0 < len -> len <= cs_avail_out (ds_strm X) -> len <= ds_pending X -> 0 <= ds_pending_out X -> ds_pending_out X + len <= PBL ->
  0 <= cs_total_out (ds_strm X) -> vtot mod 2 ^ 64 = (cs_total_out (ds_strm X) + len) mod 2 ^ 64 ->
  DI m1 M6 (fp_tail X len).
Proof using HL HRL HWF.
  intros m1 m X n vtot HDI len olen l M0 M1 M2 M3 M4 M5 M6 Hlen0 Hla Hlp Hpo0 Hpo1 Htot Evt.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof HB as (_ & _ & _ & Hpb & Epbl & _).
  assert (Hl : Z.of_nat (length l) = len) by (subst l; unfold arr_slice; rewrite arr_slice_nat_length; lia).
  (* [comment removed for export] *)
  set (st' := cs_emit (ds_strm X) l).
  assert (Eol' : Z.of_nat (length (cs_out_rev st')) = olen + len).
  { subst st' olen. unfold cs_emit. dsred. rewrite List.rev_append_rev, length_app, length_rev. lia. }
  destruct (DI_out_write m1 m X (fbytes (arr_get (ds_pending_buf X)) (ds_pending_out X) n) HDI
              ltac:(rewrite fbytes_length; fold len; lia)) as (HB0 & Cw0 & Cp0 & Ch0 & Zs0 & Zi0 & Zo0 & HMf & _).
  fold olen M0 in HB0, Cw0, Cp0, Ch0, Zs0, Zi0, Zo0, HMf.
  pose proof (HMf st' ltac:(rewrite Eol', fbytes_length; fold len; lia)) as HM0. clear HMf.
  (* [comment removed for export] *)
  pose proof (memcpy_dst_cells' m (OUTB + olen) (fbytes (arr_get (ds_pending_buf X)) (ds_pending_out X) n)) as Cnew0. fold M0 in Cnew0.
  (* [comment removed for export] *)
  pose proof HM0 as (_ & _ & _ & _ & HGR0). mappedF 6%nat M6'. mappedF 7%nat M7.
  pose proof (zsl_upd_next_out_emit DPImg.psegs M0 strm zp S (ds_strm X) l Zs0 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs1.
  rewrite Hl in Zs1. fold olen in Zs1. change (wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len))) with M1 in Zs1.
  assert (HB1 : BRm M1 X) by (apply (BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB0 | lia | cbn; lia]).
  assert (HM1 : RZmisc m1 M1 st').
  { apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM0 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply HGR0; apply M6'; cbn in Hx; lia]. }
  (* [comment removed for export] *)
  pose proof (zsl_upd_avail_out DPImg.psegs M1 strm zp S (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len) Zs1 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs2.
  change (wbytes M1 _ _) with M2 in Zs2.
  assert (HB2 : BRm M2 X) by (apply (BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB1 | lia | cbn; lia]).
  assert (HM2 : RZmisc m1 M2 st').
  { apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM1 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  (* [comment removed for export] *)
  assert (EM3 : M3 = wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (wrap64 (cs_total_out (ds_strm X) + len)))).
  { subst M3. f_equal. apply Z_to_le_bytes_mod_eq. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64).
    rewrite Evt, wrap64_mod, Z.mod_mod by lia. reflexivity. }
  pose proof (zsl_upd_total_out DPImg.psegs M2 strm zp S (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)) Zs2 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs3.
  rewrite <- EM3 in Zs3.
  assert (HB3 : BRm M3 X) by (apply (BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB2 | lia | cbn; lia]).
  assert (HM3 : RZmisc m1 M3 st').
  { apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM2 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; do 2 apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  (* [comment removed for export] *)
  pose proof (BR_st_pending_out _ _ _ _ _ _ _ _ _ _ _ HH M3 X (ds_pending_out X + len) HB3) as HB4.
  replace (PB + (ds_pending_out X + len)) with (PB + ds_pending_out X + len) in HB4 by lia. change (wbytes M3 _ _) with M4 in HB4.
  assert (Zs4 : zsl_scalars DPImg.psegs M4 strm zp S (cset_total_out (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)))).
  { apartF 1%nat 6%nat A. apply zsl_scalars_frame; rewrite ?length_Z_to_le_bytes; unfold zsl_SIZE; first [exact Zs3 | lia | cbn; lia]. }
  assert (HM4 : RZmisc m1 M4 st').
  { pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB3) as (_ & _ & _ & _ & _ & MS3 & _ & _).
    apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM3 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply MS3; unfold ds6p_SIZE, dsl_SIZE; cbn in Hx; lia]. }
  (* [comment removed for export] *)
  pose proof (BR_st_pending' _ _ _ _ _ _ _ _ _ _ _ HH M4 _ (ds_pending X - len) HB4) as HB5. change (wbytes M4 _ _) with M5 in HB5.
  assert (Zs5 : zsl_scalars DPImg.psegs M5 strm zp S (cset_total_out (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)))).
  { apartF 1%nat 6%nat A. apply zsl_scalars_frame; rewrite ?length_Z_to_le_bytes; unfold zsl_SIZE; first [exact Zs4 | lia | cbn; lia]. }
  assert (HM5 : RZmisc m1 M5 st').
  { pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB4) as (_ & _ & _ & _ & _ & MS4 & _ & _).
    apply (RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM4 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply MS4; unfold ds6p_SIZE, dsl_SIZE; cbn in Hx; lia]. }
  (* [comment removed for export] *)
  assert (OTH : forall P nn (f : Z -> Z) (w : nat), Z.of_nat w <= Z.of_nat w ->
            (P = W /\ nn = 2 * ws /\ (w = 1)%nat) \/ (P = PV /\ nn = ws /\ (w = 2)%nat) \/ (P = HD /\ nn = hs /\ (w = 2)%nat) \/ (P = INP /\ nn = ILEN /\ (w = 1)%nat) ->
            cells DPImg.psegs M0 P (Z.of_nat w) w nn f -> cells DPImg.psegs M5 P (Z.of_nat w) w nn f).
  { intros P nn f w _ HP Hc. pose proof (wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs.
    apartF 1%nat 2%nat Ap12. apartF 1%nat 3%nat Ap13. apartF 1%nat 4%nat Ap14. apartF 1%nat 8%nat Ap18.
    apartF 2%nat 6%nat Ap26. apartF 3%nat 6%nat Ap36. apartF 4%nat 6%nat Ap46. apartF 6%nat 8%nat Ap68.
    destruct HP as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]]; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *;
      (do 5 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]); exact Hc). }
  pose proof HC as HC'. pose proof Cw0 as Cw0'. pose proof Cp0 as Cp0'. pose proof Ch0 as Ch0'. pose proof Zi0 as Zi0'.
  rewrite Lw in Cw0'. rewrite Lp in Cp0'. rewrite Lh in Ch0'. unfold zsl_input in Zi0'. rewrite Ein in Zi0'.
  pose proof (OTH W (2 * ws) _ 1%nat ltac:(lia) ltac:(left; auto) Cw0') as Cw5.
  pose proof (OTH PV ws _ 2%nat ltac:(lia) ltac:(right; left; auto) Cp0') as Cp5.
  pose proof (OTH HD hs _ 2%nat ltac:(lia) ltac:(right; right; left; auto) Ch0') as Ch5.
  pose proof (OTH INP ILEN _ 1%nat ltac:(lia) ltac:(right; right; right; auto) Zi0') as Zi5.
  (* [comment removed for export] *)
  assert (Zo5 : cells DPImg.psegs M5 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
  { assert (Zo0' : cells DPImg.psegs M0 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
    { intros i Hi. rewrite cs_output_emit. cbn beta.
      destruct (Z_lt_le_dec i olen) as [Hlo|Hhi].
      - rewrite app_nth1 by (rewrite length_cs_output; lia). apply Zo0. lia.
      - rewrite app_nth2 by (rewrite length_cs_output; lia). rewrite length_cs_output.
        specialize (Cnew0 ltac:(lia) ltac:(rewrite fbytes_length; fold len; lia) (i - olen) ltac:(rewrite fbytes_length; fold len; lia)).
        cbn beta in Cnew0. rewrite fbytes_nth_mod in Cnew0 by lia.
        replace (Z.of_nat (Z.to_nat (i - olen))) with (i - olen) in Cnew0 by lia.
        replace (OUTB + olen + 1 * (i - olen)) with (OUTB + 1 * i) in Cnew0 by lia.
        replace (Z.to_nat i - length (cs_out_rev (ds_strm X)))%nat with (Z.to_nat (i - olen)) by lia.
        subst l. unfold arr_slice. rewrite arr_slice_nat_nth by lia.
        replace (ds_pending_out X + Z.of_nat (Z.to_nat (i - olen))) with (ds_pending_out X + (i - olen)) by lia.
        apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cell_mod DPImg.psegs _ _ _ _)). change (2 ^ (8 * Z.of_nat 1)) with (2 ^ 8). exact Cnew0. }
    apartF 1%nat 7%nat Ap17. apartF 6%nat 7%nat Ap67.
    do 5 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]). exact Zo0'. }
  (* [comment removed for export] *)
  assert (HD5 : DI m1 M5 (set_pending (set_strm (set_pending_out X (ds_pending_out X + len))
                                         (cset_total_out (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len))))
                               (ds_pending X - len))).
  { split; [exact HB5|]. split; [| dsred; exact HS3]. dsred. unfold RZ.
    rewrite Lw, Lp, Lh. split; [exact Cw5|]. split; [exact Cp5|]. split; [exact Ch5|]. split; [exact Zs5|].
    split; [unfold zsl_input; dsred; unfold cs_emit; dsred; rewrite Ein; exact Zi5|].
    split; [unfold zsl_outA; dsred; replace (Z.of_nat (length (cs_out_rev (cs_emit (ds_strm X) l)))) with (olen + len)
              by (unfold cs_emit; dsred; rewrite List.rev_append_rev, length_app, length_rev; lia); exact Zo5|].
    split; [eapply RZmisc_eqo; [exact HM5 | subst st'; dsred; reflexivity]|].
    unfold CST. dsred. unfold cs_emit; dsred. rewrite List.rev_append_rev, length_app, length_rev.
    repeat split; try assumption; lia. }
  unfold fp_tail. cbv zeta. subst M6.
  destruct (ds_pending X - len =? 0).
  - replace PB with (PB + 0) by lia. eapply DI_eqst; [apply (DI_st_pending_out' _ _ _ _ _ _ _ _ _ _ _ HH); [exact HD5 | reflexivity]|].
    dsred. reflexivity.
  - eapply DI_eqst; [exact HD5|]. dsred. reflexivity.
Qed.


(* [comment removed for export] *)
Lemma call_mc : forall regs m1 m X (n : nat) (ra' : word),
  DI m1 m X -> ret_ok ra' ->
  let len := Z.of_nat n in
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> len <= cs_avail_out (ds_strm X) ->
  getr regs 1 = ra' -> getr regs 10 = zw (OUTB + olen) -> getr regs 11 = zw (PB + ds_pending_out X) -> getr regs 12 = zw len ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_memcpy) : word) m s6p_rom)
           (mkst R ra' (wbytes m (zw (OUTB + olen)) (fbytes (arr_get (ds_pending_buf X)) (ds_pending_out X) n)) s6p_rom)
    /\ getr R 10 = zw (OUTB + olen)
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r).
Proof using HWF MEMCPY.
  intros regs m1 m X n ra' HDI Hret len olen Hpo0 Hpo1 Hla P1 P10 P11 P12.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & _ & _ & _ & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol). pose proof HM as (_ & _ & _ & _ & HGR).
  pose proof HB as (_ & _ & _ & Hpb & Epbl & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (wf_lbs _ HWF) as Wlbs. mappedF 7%nat M7. apartF 5%nat 7%nat Ap57.
  destruct (MEMCPY m regs (OUTB + olen) (PB + ds_pending_out X) n (fbytes (arr_get (ds_pending_buf X)) (ds_pending_out X) n) ra'
              ltac:(apply (cells_rdn DPImg.psegs m PB PBL); [exact Hpb | lia | fold len; lia | lia | lia])
              ltac:(lia) ltac:(fold len; lia) ltac:(lia) ltac:(fold len; lia) ltac:(fold len; lia)
              ltac:(intros x Hx; apply HGR; apply M7; fold len in Hx; lia) Hret P1 P10 P11 P12)
    as (R & Hms & R10 & Hfr). symex_pc_lit_in Hms.
  exists R. split; [exact Hms|]. split; [exact R10 | exact Hfr].
Qed.

(* [comment removed for export] *)
Lemma DI_init : DI mem mem ds.
Proof using HL HWF.
  pose proof (dsh_zr _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsc & Har & Hlens & HwA & HpA & HhA & HbA & Hzs & Hzi & Hzo).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  mappedF 0%nat M0. mappedF 1%nat M1. mappedF 5%nat M5.
  split.
  { apply (BR_init DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc _ mem S p PBL ds Hsc Har Hlens HbA (wf_blen _ HWF)); [exact M1 | exact M5]. }
  split; [| repeat split; reflexivity].
  unfold RZ. split; [exact HwA|]. split; [exact HpA|]. split; [exact HhA|]. split; [exact Hzs|]. split; [exact Hzi|]. split; [exact Hzo|].
  split.
  { unfold RZmisc. split; [exact (zrh_rod _ _ _ _ _ _ _ HL)|]. split; [exact (dsh_rom _ _ _ _ _ _ _ _ _ _ _ HH)|].
    split; [apply agree_out_refl|]. split; [exact M0 | intros x Hx; exact Hx]. }
  unfold CST. pose proof (wf_ao _ HWF).
  repeat split; first [exact (wf_wlen _ HWF) | exact (wf_plen _ HWF) | exact (wf_hlen _ HWF) | reflexivity | lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma DI_st_top : forall m X (a : Z) bs,
  DI m m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m (zw a) bs) (wbytes m (zw a) bs) X.
Proof using HKF HL HRL.
  intros m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | lia | lia]|].
  split; [| exact HS3]. unfold RZ.
  split; [apartF 0%nat 2%nat A; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 0%nat 3%nat A; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 0%nat 4%nat A; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 0%nat 6%nat A; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 0%nat 8%nat A; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [apartF 0%nat 7%nat A; unfold zsl_outA in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  unfold RZmisc.
  split; [split; [apply (trees_rod_clear_wr R6p _ _ (proj1 HRC)) | apply (rom_clear_wr _ _ _ _ (proj2 HRC))]; (apply wr_ok_wbytes; [apply wr_ok_refl | intros x Hx; apply MF; lia | lia | lia])|].
  split.
  { refine (rom_agree ROM [(a, Z.of_nat (length bs))] m _ HRL HRD _ _).
    - apply agree_out_wbytes; try lia; [apply agree_out_refl | apply sub_franges_here; lia].
    - intros x Hx. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x). unfold ZRF. cbn [in_franges]. lia. }
  split; [apply agree_out_refl|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.

(* [comment removed for export] *)
Lemma top_keep : forall m1 m X a (w : nat) v,
  DI m1 m X -> cell DPImg.psegs m1 a w v -> sp - FR <= a -> a + Z.of_nat w <= sp -> cell DPImg.psegs m a w v.
Proof using HKF.
  intros m1 m X a w v (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _) & (_ & _ & _ & _ & Eout & Hao & Hol)) & _) Hc Ha0 Ha1.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  apply (cell_agree_out DPImg.psegs (GDo (ds_strm X)) m1 m a w v HAG); [| lia | lia | exact Hc].
  intros x Hx Hin. exact (out_GDo _ _ _ _ _ _ _ _ _ _ _ HH _ x Hin ltac:(lia) ltac:(lia)).
Qed.

End Glue.
End FXG.
