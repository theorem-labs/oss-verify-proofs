(*                   (zlib 1.4): the P twin of flush's 1.4                 (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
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
  RomRead TreesRod FlushBlockModel BitsLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p TreesRod6p TreesApi6p DeflBlkApi6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflSlow6_1p () := KReplay.lz_vm "#$#6I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface3arrI!szk<DeflateState5cstrm00I!vZ=Z00C<!tJZ4D17b3D6P!tC$Slow6_1p3FXG4Walk2RZ!vk25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!xZ>Z01!s`>tC!vfx9ds_w_size!uG82eq!uF>6modulo!sF<3pow!ug@2C9!uKZ2E16MemRel5cells!v<\!xX$2DP5DPImg5psegs!td_8DSLayout8p_wind!ux/!},23nat!}q/!sE71!}Is7arr_len!s~xget!vZh6p_prev!srkhead!sr`Z!sr&;zsl_scalars!tkkstrm!tkh9zsl_input!{sa!#5M'BlkApi6p8zsl_outA!#6Mz6RZmisc!t,{3CSTC8!t&Z7CatExec6wbyte!xd`:SymEx2Expr2zw!#64<add!sC=mulC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!u7%!~Vwset!x'{<region_facts!#@uF1!#;ox<ds_hash_size!~Zh=p_pending_buf!u+y>ds_lit_buf!u-d!#3n&6zp_out!#>T<of_natC!#ED;length!ugy:cs_out_rev!t/y7ds!#7Y$!y|ycs_avail!w$$!wtg5zp_in!t|y8cs!#9g%!~[z8mapped_iC4!z'&9micromega;ZifyClasses;rew_iff!xe$!#FF1Peano2lt!siB5mkrelI!#Bk?!#G034Znat5Nat2Z6inj_ltK!#Gl:1!sb>9is_nonneg!ts69SatDivModCZ_mod!sP&!sW'!}<;>pow_po!t#'!#IT74True!#IV=:pow!sf9!v7,:comparison!sp>7!sL%e!#Fk;4list01I!uv5:ZM!wv,!s|$!yw$!#Oa-!sr80K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!#Y@-!sF81!t@A=!t@0C!y7<4find!#Qpe6!#54$!#;o;3fs!#<4,5Lists7ListDef3nth!v+=prod!#Zl]!#I}83ZRF!syr<DSLOW_FRAME6K!uEA1!vF=snd!tgr5rod6p!xRf9!s7$_o!#;j|3GD!#Yx=subC!#8I63not!w7<!#aF&2!sa88eq_ind_r!#;273and01!#>O{apart_ij!#NF_FillWinMem5!sv$!ySr:zr_!#K|$s!yXfAcells_write_other!#7GH3!#;F?2!#;$E8!sJF5!#9GD!t9G3!#>WA!sj7!#>W:2!v>D5Psatz06!sOK!tLO1!w=@3!x&I!#==E!w?F3!sIE7!uyK5!sOK7!#Y`cD!#P-$_!#W]/!#hl8or!#C1G6!#4v76!#4v$C;!#4Ys;!}i$16_set!vVK4!ws>3Pol01!#jh?3!#Zvr;!#gN%_se!#Q?hA!#dj,_fram!#W4h8zsl_SIZE!}ZN3!#Wb<to_na!#pzz!#WB$!#S6}9!#dw$_st!#9oe;sub_franges!#fx{in_GDo!#TJA7!#U5%!sMB9and_morph!#@F8!#Uw$fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#VuDappC!#~c?;bv_unsigned".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma Z_to_le_bytes_mod_eq : forall n a b,
  a mod 2 ^ (8 * Z.of_nat n) = b mod 2 ^ (8 * Z.of_nat n) -> Z_to_le_bytes n a = Z_to_le_bytes n b.
Proof.
  intros n a b E. rewrite <- (SymExec.Z_to_le_bytes_mod n a), <- (SymExec.Z_to_le_bytes_mod n b), E. reflexivity.
Qed.

Lemma cells_ext' : forall segs m P st w n f g,
  cells segs m P st w n f -> (forall i, 0 <= i < n -> f i = g i) -> cells segs m P st w n g.
Proof. intros segs m P st w n f g H E i Hi. rewrite <- (E i Hi). exact (H i Hi). Qed.

(* [comment removed for export] *)
Lemma cells16_set : forall segs m P (a : arr) i v v',
  cells segs m P 2 2 (arr_len a) (arr_get a) -> 0 <= i < arr_len a -> 0 <= P -> P + 2 * arr_len a <= 2 ^ 64 ->
  v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  cells segs (wbytes m (zw (P + 2 * i)) (Z_to_le_bytes 2 v)) P 2 2 (arr_len (arr_set a i v')) (arr_get (arr_set a i v')).
Proof.
  intros segs m P a i v v' Hc Hi HP HPn Ev.
  rewrite (Z_to_le_bytes_mod_eq 2 v v') by (change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); symmetry; exact Ev).
  pose proof (cells_write_cell segs m P 2 2 (arr_len a) (arr_get a) i v' Hc ltac:(cbn; lia) Hi HP HPn) as H.
  rewrite arr_len_set. refine (cells_ext' _ _ _ _ _ _ _ _ H _). intros j Hj. cbn beta.
  rewrite arr_get_set. unfold arr_inb.
  destruct (Z.eqb_spec i j), (Z.eqb_spec j i), (Z.leb_spec 0 i), (Z.ltb_spec i (arr_len a));
    cbn [andb]; subst; try reflexivity; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma keeps_prev : keeps ds_prev true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.
Lemma keeps_head : keeps ds_head true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.
Lemma keeps_hash_size : keeps ds_hash_size true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

Definition cs_io (c : cstrm) := (cs_input c, cs_next_in c, cs_avail_in c, cs_out_rev c, cs_avail_out c, cs_total_in c, cs_total_out c, cs_msg c, cs_adler c).
Definition ds_io (s : deflate_state) := cs_io (ds_strm s).
Lemma keeps_io : keeps ds_io true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

(* [comment removed for export] *)
Definition ds_sizes (s : deflate_state) := (ds_w_size s, ds_hash_size s, ds_lit_bufsize s).
Lemma keeps_sizes : keeps ds_sizes true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

Lemma tfb_sizes : forall s buf len last, ds_sizes (tr_flush_block s buf len last) = ds_sizes s.
Proof. intros. rewrite (k_tr_flush_block ds_sizes keeps_sizes). unfold tfb_X0. destruct (_ && _); [destruct s|]; reflexivity. Qed.
Lemma tfb_window : forall s buf len last, ds_window (tr_flush_block s buf len last) = ds_window s.
Proof. exact tr_flush_block_window. Qed.
Lemma tfb_prev : forall s buf len last, ds_prev (tr_flush_block s buf len last) = ds_prev s.
Proof. intros. rewrite (k_tr_flush_block ds_prev keeps_prev). unfold tfb_X0. destruct (_ && _); [destruct s|]; reflexivity. Qed.
Lemma tfb_head : forall s buf len last, ds_head (tr_flush_block s buf len last) = ds_head s.
Proof. intros. rewrite (k_tr_flush_block ds_head keeps_head). unfold tfb_X0. destruct (_ && _); [destruct s|]; reflexivity. Qed.
Lemma tfb_io : forall s buf len last, ds_io (tr_flush_block s buf len last) = ds_io s.
Proof.
  intros. rewrite (k_tr_flush_block ds_io keeps_io). unfold tfb_X0. destruct (_ && _); [|reflexivity].
  unfold ds_io. rewrite set_strm_strm. destruct (ds_strm s); reflexivity.
Qed.

(* [comment removed for export] *)
Lemma tfb_strm_eq : forall s buf len last,
  ds_strm (tr_flush_block s buf len last) = cset_data_type (ds_strm s) (cs_data_type (ds_strm (tr_flush_block s buf len last))).
Proof.
  intros. pose proof (tfb_io s buf len last) as E. unfold ds_io, cs_io in E.
  destruct (ds_strm (tr_flush_block s buf len last)), (ds_strm s). cbn in E |- *. unfold cset_data_type. cbn. congruence.
Qed.

Lemma zsl_vals_data_type : forall zp S st v, list_upd (zsl_vals zp S st) 11 v = zsl_vals zp S (cset_data_type st v).
Proof. intros zp S st v. destruct st; reflexivity. Qed.

(* [comment removed for export] *)
Lemma tr_flush_bits_cases : forall s,
  tr_flush_bits s = s
  \/ tr_flush_bits s = set_bi_valid (set_bi_buf (put_byte s (ds_bi_buf s)) (Z.shiftr (ds_bi_buf s) 8)) (ds_bi_valid s - 8)
  \/ tr_flush_bits s = set_bi_valid (set_bi_buf (put_byte (put_byte s (Z.land (ds_bi_buf s) 255)) (Z.shiftr (wrap16 (ds_bi_buf s)) 8)) 0) 0.
Proof.
  intros s. unfold tr_flush_bits, bi_flush, put_short.
  destruct (ds_bi_valid s =? 16); [right; right; reflexivity|].
  destruct (8 <=? ds_bi_valid s); [right; left; reflexivity | left; reflexivity].
Qed.

Definition ds_nobits (s : deflate_state) :=
  (ds_window s, ds_prev s, ds_head s, ds_strm s, ds_sizes s, ds_pending_out s, arr_len (ds_pending_buf s)).

Lemma tr_flush_bits_nobits : forall s, ds_nobits (tr_flush_bits s) = ds_nobits s.
Proof.
  intros s. destruct (tr_flush_bits_cases s) as [E|[E|E]]; rewrite E; [reflexivity| |];
    unfold ds_nobits, put_byte; dsred; unfold ds_sizes; dsred; rewrite ?arr_len_set; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Record DWF (ds : deflate_state) : Prop := {
  wf_wlen : arr_len (ds_window ds) = 2 * ds_w_size ds;
  wf_plen : arr_len (ds_prev ds) = ds_w_size ds;
  wf_hlen : arr_len (ds_head ds) = ds_hash_size ds;
  wf_blen : arr_len (ds_pending_buf ds) = ds_lit_bufsize ds * 4;
  wf_lbs : 1 <= ds_lit_bufsize ds < 2 ^ 16;
  wf_wsz : 512 <= ds_w_size ds <= 32768;
  wf_hsz : 1 <= ds_hash_size ds <= 65536;
  wf_ao : 0 <= cs_avail_out (ds_strm ds) < 2 ^ 32 }.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Record DSH (ROM : (word -> option byte) -> Prop) (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs)
           (ds : deflate_state) (flush : Z) (ra : word) (sp : Z) : Prop := {
  dsh_L : ZRH6p DSLOW_FRAME6 mem S sp p zp ds;
  dsh_ret : ret_ok ra;
  dsh_zr : ZR6p mem S p zp ds;
  dsh_flush : 0 <= flush <= 5;
  dsh_wf : DWF ds;
  dsh_rom : ROM mem;
  dsh_roml : rom_local6p ROM }.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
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
Local Abbreviation SP := (sp - 128).
Hypothesis HH : DSH ROM mem S p zp ds flush ra sp.

Let HL : ZRH6p DSLOW_FRAME6 mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ HH.

(* [comment removed for export] *)
Definition Fd : franges := ZRF DSLOW_FRAME6 S sp p zp ds.
(* [comment removed for export] *)
Definition GD : franges := (sp - 336, 208) :: tl Fd.
(* [comment removed for export] *)
Definition GDo (st : cstrm) : franges :=
  [(sp - 336, 208); (S, ds6p_SIZE); (W, 2 * ws); (PV, 2 * ws); (HD, 2 * hs); (PB, PBL); (strm, zsl_SIZE);
   (OUTB, Z.of_nat (length (cs_out_rev st)))].

Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc Fd mem S p PBL).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma region_facts :
  336 <= sp <= 2 ^ 63
  /\ (0 <= S /\ S + 5968 <= 2 ^ 63) /\ (0 < W /\ W + 2 * ws <= 2 ^ 63)
  /\ (0 <= PV /\ PV + 2 * ws <= 2 ^ 63) /\ (0 <= HD /\ HD + 2 * hs <= 2 ^ 63)
  /\ (0 <= PB /\ PB + PBL <= 2 ^ 63) /\ (0 <= strm /\ strm + 112 <= 2 ^ 63)
  /\ (0 <= OUTB /\ OUTB + (OLEN0 + AV0) <= 2 ^ 63)
  /\ (0 <= INP /\ INP + ILEN < 2 ^ 63).
Proof.
  pose proof (zrh_sp _ _ _ _ _ _ _ HL) as Hsp. pose proof (zrh_W _ _ _ _ _ _ _ HL) as HW0. pose proof (zrh_in _ _ _ _ _ _ _ HL) as HI.
  pose proof (zrh_rng _ _ _ _ _ _ _ HL) as HR. unfold zr_regions, DSLOW_FRAME6, ds6p_SIZE, zsl_SIZE in *.
  repeat match type of HR with Forall _ (_ :: _) => apply Forall_cons_iff in HR; destruct HR as [? HR]; cbn [fst snd] in * end.
  repeat split; lia.
Qed.

(* [comment removed for export] *)
Lemma apart_ij : forall i j, (i < j)%nat -> (j < 9)%nat ->
  apart (nth i (zr_regions DSLOW_FRAME6 S sp p zp ds) (0, 0)) (nth j (zr_regions DSLOW_FRAME6 S sp p zp ds) (0, 0)).
Proof. intros i j Hij Hj. apply apart_get; [exact (zrh_apart _ _ _ _ _ _ _ HL) | exact Hij | cbn; lia]. Qed.

(* [comment removed for export] *)
Ltac apartF i j H := pose proof (apart_ij i j ltac:(lia) ltac:(lia)) as H; unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DSLOW_FRAME6 in H.

Lemma mapped_i : forall i, (i < 8)%nat ->
  mapped mem (fst (nth i (ZRF DSLOW_FRAME6 S sp p zp ds) (0, 0))) (snd (nth i (ZRF DSLOW_FRAME6 S sp p zp ds) (0, 0))).
Proof.
  intros i Hi. pose proof (zrh_map _ _ _ _ _ _ _ HL) as HM. unfold ZRF in HM |- *.
  do 8 (destruct i as [|i]; [apply Forall_inv in HM; exact HM | apply Forall_inv_tail in HM]). lia.
Qed.
Ltac mappedF i H := pose proof (mapped_i i ltac:(lia)) as H; unfold ZRF in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DSLOW_FRAME6 in H.

Lemma BRH_d : BRH Fd S p PBL.
Proof.
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). apartF 1%nat 5%nat A15.
  unfold BRH, Fd, ZRF, ds6p_SIZE, dsl_SIZE. split; [lia|]. split; [lia|]. split; [lia|].
  split; [apply sub_franges_later; apply sub_franges_here; unfold ds6p_SIZE, dsl_SIZE; lia|].
  split; [apply sub_franges_later; apply sub_franges_here; unfold ds6p_SIZE, dsl_SIZE; lia|].
  split; [apply sub_franges_later; apply sub_franges_here; unfold ds6p_SIZE, dsl_SIZE; lia|].
  do 5 apply sub_franges_later. apply sub_franges_here; lia.
Qed.

Lemma HFS_d : sub_franges Fd S ds6p_SIZE.
Proof. unfold Fd, ZRF. apply sub_franges_later; apply sub_franges_here; lia. Qed.

(* [comment removed for export] *)
Lemma in_Fd : forall x,
  (sp - 336 <= x < sp \/ S <= x < S + 5968 \/ W <= x < W + 2 * ws \/ PV <= x < PV + 2 * ws \/ HD <= x < HD + 2 * hs
   \/ PB <= x < PB + PBL \/ strm <= x < strm + 112 \/ OUTB <= x < OUTB + (OLEN0 + AV0)) ->
  in_franges Fd x.
Proof. intros x Hx. unfold Fd, ZRF, ds6p_SIZE, zsl_SIZE, DSLOW_FRAME6. cbn [in_franges]. lia. Qed.

Lemma in_GD : forall x,
  (sp - 336 <= x < sp - 128 \/ S <= x < S + 5968 \/ W <= x < W + 2 * ws \/ PV <= x < PV + 2 * ws \/ HD <= x < HD + 2 * hs
   \/ PB <= x < PB + PBL \/ strm <= x < strm + 112 \/ OUTB <= x < OUTB + (OLEN0 + AV0)) ->
  in_franges GD x.
Proof. intros x Hx. unfold GD, Fd, ZRF, ds6p_SIZE, zsl_SIZE, DSLOW_FRAME6. cbn [in_franges tl]. lia. Qed.

Lemma GD_Fd : forall x, in_franges GD x -> in_franges Fd x.
Proof. intros x Hx. unfold GD, Fd, ZRF, ds6p_SIZE, zsl_SIZE, DSLOW_FRAME6 in *. cbn [in_franges tl] in *. lia. Qed.

Lemma in_GDo : forall st x,
  (sp - 336 <= x < sp - 128 \/ S <= x < S + 5968 \/ W <= x < W + 2 * ws \/ PV <= x < PV + 2 * ws \/ HD <= x < HD + 2 * hs
   \/ PB <= x < PB + PBL \/ strm <= x < strm + 112 \/ OUTB <= x < OUTB + Z.of_nat (length (cs_out_rev st))) ->
  in_franges (GDo st) x.
Proof. intros st x Hx. unfold GDo, ds6p_SIZE, zsl_SIZE. cbn [in_franges]. lia. Qed.

Lemma GDo_GD : forall st x, in_franges (GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 -> in_franges GD x.
Proof. intros st x Hx Hle. unfold GDo, GD, Fd, ZRF, ds6p_SIZE, zsl_SIZE, DSLOW_FRAME6 in *. cbn [in_franges tl] in *. lia. Qed.

Lemma GDo_mono : forall st st' x, in_franges (GDo st) x ->
  Z.of_nat (length (cs_out_rev st)) <= Z.of_nat (length (cs_out_rev st')) -> in_franges (GDo st') x.
Proof. intros st st' x Hx Hle. unfold GDo, ds6p_SIZE, zsl_SIZE in *. cbn [in_franges] in *. lia. Qed.

Lemma out_GD : forall x, in_franges GD x -> ~ (sp - 128 <= x < sp).
Proof.
  intros x Hx. pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apartF 0%nat 1%nat A01. apartF 0%nat 2%nat A02. apartF 0%nat 3%nat A03. apartF 0%nat 4%nat A04.
  apartF 0%nat 5%nat A05. apartF 0%nat 6%nat A06. apartF 0%nat 7%nat A07.
  unfold GD, Fd, ZRF, ds6p_SIZE, zsl_SIZE, DSLOW_FRAME6 in Hx. cbn [in_franges tl] in Hx. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma GD_img : forall x, in_franges GD x -> IMG6P_LO <= x < IMG6P_HI -> False.
Proof. intros x Hx Hi. exact (zrh_img _ _ _ _ _ _ _ HL x (GD_Fd x Hx) Hi). Qed.

Lemma GDo_img : forall st x, in_franges (GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 ->
  IMG6P_LO <= x < IMG6P_HI -> False.
Proof. intros st x Hx Hle Hi. exact (GD_img x (GDo_GD st x Hx Hle) Hi). Qed.

Lemma out_GDo : forall st x, in_franges (GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 -> ~ (sp - 128 <= x < sp).
Proof. intros st x Hx Hle. exact (out_GD x (GDo_GD st x Hx Hle)). Qed.

(* [comment removed for export] *)
Definition CST (w pv hd : arr) (st : cstrm) : Prop :=
  arr_len w = 2 * ws /\ arr_len pv = ws /\ arr_len hd = hs /\ cs_input st = cs_input (ds_strm ds)
  /\ Z.of_nat (length (cs_out_rev st)) + cs_avail_out st = OLEN0 + AV0
  /\ 0 <= cs_avail_out st /\ OLEN0 <= Z.of_nat (length (cs_out_rev st)).

(* [comment removed for export] *)
Definition RZmisc (m1 m : word -> option byte) (st : cstrm) : Prop :=
  rod6p m /\ ROM m /\ agree_out (GDo st) m1 m /\ mapped m (sp - 336) 336 /\ (forall x, mem x <> None -> m x <> None).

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
Proof.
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
Proof.
  intros m1 m st st' (HRC & HRD & HAG & MF & HGR) Hle. unfold RZmisc.
  split; [exact HRC|]. split; [exact HRD|]. split; [| split; [exact MF | exact HGR]].
  intros x Hx. apply HAG. intros Hin. apply Hx. exact (GDo_mono st st' _ Hin Hle).
Qed.

Lemma RZmisc_eqo : forall m1 m st st',
  RZmisc m1 m st -> cs_out_rev st' = cs_out_rev st -> RZmisc m1 m st'.
Proof. intros m1 m st st' H E. apply (RZmisc_mono m1 m st st' H). rewrite E. lia. Qed.

Lemma RZ_st_S : forall m1 m w pv hd st (b : Z) bs X,
  RZ m1 m w pv hd st -> BRm m X ->
  S <= b -> b + Z.of_nat (length bs) <= S + 5968 ->
  RZ m1 (wbytes m (zw b) bs) w pv hd st.
Proof.
  intros m1 m w pv hd st b bs X HR HB Hb0 Hb1.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  unfold RZ.
  split; [apartF 1%nat 2%nat A2; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 1%nat 3%nat A3; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 1%nat 4%nat A4; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 1%nat 6%nat A5; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 1%nat 8%nat A8; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [apartF 1%nat 7%nat A6; unfold zsl_outA in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _).
  apply RZmisc_st; [exact HM | lia | lia | intros x Hx; apply in_GDo; lia | lia | intros x Hx; apply MS; unfold ds6p_SIZE, dsl_SIZE; lia].
Qed.

Lemma RZ_st_PB : forall m1 m w pv hd st (b : Z) bs X,
  RZ m1 m w pv hd st -> BRm m X ->
  PB <= b -> b + Z.of_nat (length bs) <= PB + PBL ->
  RZ m1 (wbytes m (zw b) bs) w pv hd st.
Proof.
  intros m1 m w pv hd st b bs X HR HB Hb0 Hb1.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  unfold RZ.
  split; [apartF 2%nat 5%nat A2; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 3%nat 5%nat A3; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 4%nat 5%nat A4; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 5%nat 6%nat A5; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 5%nat 8%nat A8; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [apartF 5%nat 7%nat A6; unfold zsl_outA in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & _ & MP & _).
  apply RZmisc_st; [exact HM | lia | lia | intros x Hx; apply in_GDo; lia | lia | intros x Hx; apply MP; lia].
Qed.

Lemma RZ_st_frame : forall m1 m w pv hd st (b : Z) bs,
  RZ m1 m w pv hd st ->
  sp - 336 <= b -> b + Z.of_nat (length bs) <= sp - 128 ->
  RZ m1 (wbytes m (zw b) bs) w pv hd st.
Proof.
  intros m1 m w pv hd st b bs HR Hb0 Hb1.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  unfold RZ.
  split; [apartF 0%nat 2%nat A2; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 0%nat 3%nat A3; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 0%nat 4%nat A4; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 0%nat 6%nat A5; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 0%nat 8%nat A8; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [apartF 0%nat 7%nat A6; unfold zsl_outA in *; apply cells_write_other; try lia; exact Zo|].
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
Proof.
  intros m X b bs HB Hb0 Hb1 DS DP HF.
  apply (BR_st_other DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc Fd mem S p PBL BRH_d m X b bs HB Hb0 Hb1); [unfold ds6p_SIZE, dsl_SIZE; exact DS | exact DP | exact HF].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma RZ_st_prev : forall m1 m w pv hd st i v v',
  RZ m1 m w pv hd st -> 0 <= i < ws -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  RZ m1 (wbytes m (zw (PV + 2 * i)) (Z_to_le_bytes 2 v)) w (arr_set pv i v') hd st.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflSlow6_1p ()) [] "#'Ypp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]S1=Q!s%$g0041g005OS1>Q!s%$g005mS1?f8f7f6f5f4f3O6g007HS1@g007cS1Ag008?S1Bf3O2S1Cg008]S1Df3g0099S1Ep,2dsO1O2O2g00:YS1F!t'%;3S1Gf2g00;SS1Hg00<0S1I!ud$!u\&JQ1IQ16O1S1KO2S1LO2Q1Gf3Q1LO2O3f2Q1?f;f:f9!ts%O6Q!th$<NS1Mg00=WS1Nf;g00>dS1Op,1pO1!sz$3O1g00@2S1Pg00@QS1Q!s8$A0S1RQ1>f:!t}$BHS1S!s5&O7Q1@Q1MQ!sy&C`S1T!sy'JQ1P!s%$Q!u0%UQ!sm%9O2Q!sh%9!sh5DlS1V!sh-!s['8!s[+8!s[&g00F8S1W!s`'GIS1X!s`%p,2zpp,1Sf7!uu'HUS1Y!sQ$!sC$f7O4!s?%IdS1Z!s<,3!s<%K<S1[f<f;f7O3g00L[S1\!vs'O4O2!s$,Q1?f=g00N7S1]f<g00O?S1^g00PIS1_Q!v/'g00PfS1`Q1Jf7O2S1aO2!s<$QCS1bQ1Uf6!x/$;g00R@S1c!w&$f7f5O4f9f8O6f0!vG&=Q!x#3!w-'!vL&<O2S1d!vO&!s3$e!w//>Q!wl0UQ1dQ!sH4!wL7;!wL+;!x%+W!sV&!wB4:!wB$Q!w=%>!w#%:!w=$Q1Z!s7,3!s7$[f?f>!s4%\f=!w@$:!w-3!tk'?!u54!tk$=!tk+=!yn1?!uC4!ue-W!sH&!u54;!u5/?!t|%;!u5+!s7+!u5'@f?!s4%\f>!u7%!u5/Q1?fAQ1]f@Q1^Q!y+-Q!y#%;!sM$1Q!xw%:!xw$?Q!xr%>f;f9O4f=f<!xr-A!u{9?O2S1f!u~&!s3$g!v%/B!v%4fQ!sH+W!sH&!v%4>!v%/B!up%>!v%+!s7+!v%'CfB!s4%\fA!v6$>!v%1!t['C!y{9@!x6+@!y{1C!ti6?!ti/C!tX%?!ti+!s7+!ti'DfC!s4%\fB!tk%!ti,Q1?fEQ1]fD!wj9?!wj0>!wj$C!wj&Bf?f=O4fAf@!wj-E!uW9B!uW+B!uW1F!uW6B!uW/F!uF%B!uW+!s7+!uW'GfF!s4%\fE!ud$B!uW/!t7'G!t76C!t7/G!s~%C!t7+!s7+!t7'HfG!s4%\fF!t9%!t7'Q1?fIQ1]fH!vf9C!vf0B!vf$G!vf&FfCfAO4fEfD!vf%!t}$I!t}6E!t}/J!tl%F!t}+!s7+!t}'KfJ!s4%\fI!u2$F!t},!sl'K!s[%G!sl+!s7+!sl'LfK!s4%\fJ!sn%!sl%Q1?fMQ1]fL!ui9G!ui0F!ui$K!ui&JfGfEO4fIfH!ui%!tZ$M!tI%I!tZ+N!s7%J!tZ+OfN!s4%\fM!tg$J!tZ'!sV$O!sV%K!sV+PfO!s4%\fN!sX%O4!u0%QQ1]fP!u09K!u00J!u0$O!u0&NfKfIO4fMfL!u0%ZfQ!tD%M!tD+SfRfN!tD%Q!tQ$N!tD%!sC$TfSfO!sC%R!sE%O4Q1?fUQ1]fT!t_9O!t_0N!t_$S!t_&RfOfMO4fQfP!t_%[fVfUfQ!t1%U!t>$RO4g00SX!tQ$@Q1AQ!#B>%!#E&+U=S1h!s4$h!#BX-iO1!s$/S1jp,2spO2Q1A!s0$Q1HQ!#B~%h!s%1!sh&k!s`'lO1S1mO2S1nO2O2S1o!t]-Bp,1S!s|$Q1_p,1S!tp2Q!tk0!t/%iO1S1pO1S1q!tt1!s$$2S1rQ!t9's!t9'DQ1B!#?/'O2S1t!tA%!#?C,`!uF$!#F-+S1uO2S1v!ss$S1wO2S1x!u1/!wt+O2S1y!sv'!x0+uO2!sa&zO2S1{!sa1V!sa,|!sa'V!tY/g00UbS1}!#Gf,S1~!sx%20O2S21!sx/g00WES22!s}'!sz&!s7'Q1`g00XX!st&!w+$4O1S23!t#$24!vQ'25!tv1X!tv+26!tv'!s:&!wq4kO1S27!yJ+28O2S29!u%&:O2S2;!u%2Z=S2<!|U$!t1%=!u,'!s;'Q1_g00[IS2>g00[iS2?!#J\$\IS2@g00]jS2A!vB'!sj$BO1S2Cg00_HS2DQ!sD-S2EO2S2F!w_'2GO2S2H!t_/`kS2I!t_-J!yQ$_Q!s;+!#:u$g00b6S2K!t+1LO2S2M!t++NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2V!#3&%oQ2VQ1?fZQ1]fY!~p9T!~p0S!~p$X!~p&WfTfRO4fVfU!~p%!sw%@Q1sQ2UQ1?f^Q1]f]!t$9X!t$0W!t$$\!t$&[fXfVO4fZfY!t$%!sw%@Q1xQ2TQ1?fbQ1]fa!t$9\!t$0[!t$$`!t$&_f\fZO4f^f]!t$%!sw%@Q1{Q2SQ1?ffQ1]fe!t$9`!t$0_!t$$d!t$&cf`f^O4fbfa!t$%!sw%@Q21Q2RQ1?fjQ1]fi!t$9d!t$0c!t$$h!t$&gfdfbO4fffe!t$$!sw&@Q25Q2QQ1?fnQ1]fm!t$9h!t$0g!t$$l!t$&kfhffO4fjfi!t$%!sw%@Q2;Q2PQ1?frQ1]fq!t$9l!t$0k!t$$p!t$&oflfjO4fnfm!t$%!sw%@Q2HQ2OQ1?fvQ1]fu!t$9p!t$0o!t$$t!t$&sfpfnO4frfq!t$%HQ2OfQQ1\fwfvfuft!#=m%FQ1>!#DC%xO2Q1u!#;~%!s>-wO2!#7$,!sE4vO2Q!#5g+!sE+=Q2KfuO1Q2L!sZ0_Q2>Q2?Q1>Q2@fuO1O2O1S2WQ2D!s4%Q2!#Aj&AQ1B!s=,1AQ2CQ2WO2!s$,Q1?f{Q1]fz!vA9u!vA0t!vA$y!vA&xfufsO4fwfv!zI%!uJ-zO2S2X!v+22X!u}?y!u}>x!u}Cx!u}'YQ2D!s4%!u}5x!u}/Y!u}1!tZ1{!wx;2X!tr<y!trCy!tr'ZQ2D!s4%!tr5y!tr/Z!wo0p+01@Q1]f~!wr9y!wr0x!wr$}!wr&|fyfwO4f{fz!wr4}O2S2[!uf:[!uf<|!ufC|!uf'\Q2D!s4%!uf5|!uf/\!wX=~!y4>}!tXC}!tX']Q2D!s4%!tX5}!tX/]!w>2DQ1]p+01C!wA9}!wA0|O2O3p+01B!wD%p+01Af}f{O4!x2$f~!wJ3!sH$!uX=!sE%!u[A!sJ&!u^%^Q2D!s7+!ua4!s@,!ud&^!w<3!tC'B!tCFB!tC'_!t%&B!tC<B!tC/_!w#0H!w#&G!w#8!sc%!w&-!vO&!w,%F!w,,E!sP$p+01@!w3%!tF$C!w6+!uO'D!uOFE!uO'`!u5&E!uO<E!uO/`!{$4!t%4F!t%'a!sg&F!t%<F!t%/a!vP-L!vP&K!vP<F!vP3E!vP'J!vP,I!sP$!v2%!vP$Hp+01G!z`/!u54H!u5%!tp&H!u2<I!u2/!si1!sA$!s&$2!s\3J!s\=J!s\'!uz&P!uz&O!uz<J!uz3I!uz'N!uz,M!sP$!uB%!uz$Lp+01K!uz%!th-L!th=M!th'g00cUQ1PQ1UO1S2bg00e6S2cg00eaS2dQ2b!#js&!s%'2bO1S2eO1S2fO1S2gO1S2hO1S2iO2S2jQ1D!#QH&!#Q<$2k!s6$5O1S2lO2S2mg00f9S2ng00f^S2o!tg$dQ2>Q1Dg00g=S2pQ2bQ2kg00g_S2q!sH$kO2S2rQ2iQ2lQ!s:&!sw$sO<S2tg00h9S2uQ!#KD$v!v''CO2S2wQ2u!uy0OO1O2S2xO1!sN'>Q2x!v2&h^S2y!vG$Q!#oV$AQ!}^%M!s3'!s>$S2z!s4'G!xG&LO2O2!#rA$!s+%g00iOS2{Q1JQ1mO2S2|!#Rh&JO2S2}!sh'mO2!s?'n!si'S2~!s/&3!xJ'!s\$31g00j7S32g00jSS33!t,%f1O3pB0000i202HapB0120S34Q31Q3!u1+n!tq-!sF$5Q!to&KO2S36Q!td,K!td,L!td+37!s/'8!t#&!tO&K!tO,!tI'9!sH&2z!tA1:Q!w$%S!w$2SO2Q!vu2U!vu6f2Q2qg00k7g00k]!v8'O2Q2}eS3;O1S3<Q37f5Q!s3%=Q2~g00l>S3>g00l^S3?O1g00mJS3@Q!s3'jS3AQ1>!s3$nHS3B!s3+fS3Cg00oJS3D!s;&105S3Eg010TS3FQ3Fg0114S3Gg011TS3HQ1>g012?S3I!{$+3Jg012bS3KQ!s<&lO2S3LO4g013IS3MO7g013iQ!t6&Q3GO2S3Ng014Kf!up'15=S3Og015]S3PO2Q1FQ!s6$6=f0f2O2Q3PO3dg016iQ1>Q1Bf1O3O4S3Qi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q2mf0i247__arith!s<$4i256__sat6!s6$5i26!s6%4!s6$6S3Ri27!s9%2!s9$7i28!s6%3!s6$8!sO%i29!s<%5!s6$9!su':!s<%7!s6$:i2;5cstr0!s5$;i2<4cstr!s4$<O4O2g017HS3Sp,3memg018R!um$>g018oS3Tg019K!s9%O2S3UQ2bg019kg01;>S3Vp,1Sp,2spp,1p!#fu%2dsO6g01<Z!s_%!y}$BO4S3WO4S3XO3g01=:!sC&3XO3!#PW$[p+01T!{5$!#3r$3Q1@g01=WS3Y!sB$O1Q1@p,3ROM!s6,g01>lS3Zg01@9S3!sl$PO1!{j$!sL%3Q1@Q3!s{$Tg01AUS3\!#aA%jO2S3]Q1jO3Q19g01B2S3^Q1FQ1;!v3%f0!zs$BKS3_Q1:O1S3`O3O1S3aQ!sP++01Vf1O1Q!sB%!||%i2=1x!}p$=!#A>/V!#:p%U!#:p;P!#:p2O!#:p&T!#:p+!uF$Pp+01N!#:p$Rp+01QO6f0Q!vN%V!vN2W!s6$Q3ZQ!vD%S!vD%X!sB%!vD-WQ!v2,Q!u^2Y!u^4!uY1!t>-X!t>2T!t>%!tj$X!t>/X!t>>Z!t>>!vo&Z!vo&Y!vo<T!vo3S!vo'X!vo,Wp!z>'R!vo%Vp+01UO6f0!uJ,Z!uJ2W!uJ%\p+01[!uJ/[!uJ>]!uJ@!t+-X!t+%!uT$\!t+/\!t+>^!t+<!vN&^!vN&]!vN<X!vN3W!vN'\!vN,!tp%p!z#$!vN$Zp+01!#_N$!u8+Z!u8%_!tF$!u8/_!u8>a!u8>!sf'`!sf>b!sf:!uv&b!uv&a!uv<\!uv3[!uv'`!uv,!uJ$!xg$Z!uv%^p+01!#aD$!tr%b!tr>e!tr:g01BmS3bQ!#PG-bO2S3c!s9$!#},%!u9&e!u9<`O2O2S3d!u</_O2S3eO3S3f!$,rAp+01dO2S3g!#{J$!s6+h!$$6,Q3f!tG-JQ1Uf0!sU%!vC,c!tZ$!v<$O4S3iO2O7S3j!sj1!#|m03c!tB,!uo$k!#|l,!sV$!#y]2p+01a!#y`,Q3f!sB%!s>$4S3l!sA$Z!s>13S3m!s>$!zg$fQ3f!s>&Q!xD%dQ3i!tR$!sm&!#58$!s$'i2>1zpB012>g01CKS3n!w`0d!w`<_!w`%o!w`/^O2S3pO3S3q!w`FcO2S3r!vD,c!$/p/Q3q!w]2!vq+!w^,!uK$!{$$]O4S3s!w^%t!sk1!$%M5!v&%2!tJ,a!s`%u!wh-q!wh9`O6S3v!wk-q!wS+`O4S3w!wk'!s>/3S3x!wk,eQ3q!s>+y!wn&cQ3s!tX$!sp+zO2S3{O2S3|O2S3}O2S3~O2S40O2g01CfS41Q1UQ2bQ2cQ2d!s2%!#I'%J!#EH$42Q2nQ!#M}0Q2p!v#$J!#M_%1JO2S43!#N4$Q2rO<Q2vQ!#MM4aO1O2S44O1S45!#MP+!s7%6O2S47!#IO%_!#M9$48!#IR+_!#IR4a!#IR5S49Q2|Q30Q34Q35Q36Q38Q39Q!#JS'e!t&&:!t&,e!t&5g!t&8;Q3<Q37Q3=Q2~Q3>Q3?O1Q!#Iy%Q!#It%Q!#Io%Q3C!#HU+EQ3F!s%$GQ3HQ1>!#I6%!vY%<Q3KQ3JO4Q3MO7Q3NQ3Q!#H/$!#G{$!#Gr%42f!#FA$!#GM$!#Fr$!#Gi$7!#G<-!#G2-!#G$$!#Fw$!#Fo&!x\&!#TM$2iO1S4=!xd%!#Su%hQ14O1O1S4>O2S4?!xq9!x]'Q4=Q4>!xz&!sX%@!xq+45Q47Q48Q!w^>4:Q!vxpJQ!#M6'!t]%A!vxD?!vxiO4g01EGS4BQ3TQ3UQ1Ug01FTQ!#JA=S4CQ3WO4!sX&2bQ!s7&S4D!}^$GnS4EQ1N!z{&!#5m:3gQ3hQ3dQ3ep+01W!}:9b!}:%FO1S4G!}:-!s7$HO2S4I!|6&`!|6&J!|6,`!|65b!|68K!}:Bf!t&&L!t&,f!t&5h!sL&M!t,3N!}=t!vj%O2S4Og01ICS4PQ4O!yMC1A!wL,!sh'!y_7S4Q!ybSS4R!|P'GQ4IQ4JQ!vt>4LQ!v31p-0!uT$!v91g01IjS4SQ1>f!uc$T!vC'g01JHS4U!vH7g01JlS4V!vd9!v{FBO2S4WQ3Kg01KPS4X!s<$3O2S4Y!w%&g01L3S4Z!ss7f3O6S4[O7Q3_Q3F!x@C4WQ4PQ!t$+S4\O8!x0;i2?4__x1pB012?i2@4__p!s4%@!va&1!$3C%f0O2f!#dC%1B!v]%]!#F0,?!s+$@f0Q1w!}[+f|O3!x}5!xzS!xwB!#_e%IQ17O1S4^O2S4_!#_m+4^!#_m+HQ1J!s7$S4`!#_x'4a!s/'b!#_x/4^!#_x34c!#aC/!sk,!#`$%4d!~K6!}}'e!~K,h!~K5j!#3O7f!{;,4af8!#_v$4g!{H,!#ZE&LWS4hQ3?g01M7S4ig01McS4j!sD%NLS4k!sR$UO2S4lQ!s?$Q!s:&!$Td%2S4m!s9'QO2S4nO3S4oO3S4pg01O5S4qO2!|b'O3S4r!|g-OaS4s!s{$!s+%!|s$!{J$tf2!#4B&O4f!#4N'O4S4u!#4S'!}19!{PB!|W%2!#4j'vg01P?S4wg01PfS4x!sL$<!sO'4O2S4yO3S4z!#50'!|`&!tM:!~S:!}^:5O6S4{!u&@g01QIS4|!tg$YQ4zO3S4}Q4Pg01QlS4~!u$&11Q1l!w'$50!tz&O7S51!~aJ!t-+!ux%OQ4vO3O3S52!~z$!t4+8O3S53!#30&54O8!#32<!#3&&A4__x2!s4$Ai2B4__x!sB%B!#3>0!s%%FQ1>f!#|'&2O2S55O3Q1@f4!{d$_!sB+3O2S56O2S57!$<y&5!#F}$_f2!sJ$!#9X$f!$=G$59!}41!#450A!s+$B!#4A+t!$%'+!#L/'22O2!#4X+fp+01@O!#49$4i2C!#dq$!#4O$C!#4mWCi2D!sl%!sB%D!s+$!#5'H!#:|B!w+,!~U$Q4i!~2'!~;&g01ROS5:!s1%S8Q!#H<&5;Q4mO3Q!~=$5<O3Q!~525=!#?1'!~&/!w<$>!}v05?!}vC!|O;\!|R;4O6S5@!}P\!#;`Fv!~['4{!#<BQ!|e2<!|e+!#H/&!|NE!|F%!|8%i2E4__p!|Z%ES5B!xF0!#{r&f0O2S5Cf!#|--!wS%Df4!#<~&!|4%!|N%E!{}B@!s+$ES5Ff0Q!$%m$k!$In-Q1z!s:&!#V<%fxp+01g!|&'!{rX!#C]&5GQ3bQ2oQ1U!s+$!$Gw$!#Xn6a!~F%HQ2>f0O1O2S5I!~R$i2F1n!vR$FS5J!|VB4_Q4bQ4cQ!#=114eQ!#<K0Q!#<D&!#4n/!{r4!{h$4tO4S5K!{c[{!#7dP!#:^'!#~T%2S5LO3S5MO3S5NQ4PQ!#8r,!#:pp6O6S5O!t}BvQ3KQ5L!tQ5!u\F5AQ4<O3!u;$3!|SW!#9k&!|Q&P!x/31@f!#Kn$_f0Q55O!$Kb$!|Y$f5Q1Df2!#9p$Q!|X&_Q5E!#5~%R!#9XK!|_'S!$+t&p+01nO2Q1y!|g,!s:$!|b,{p+01jO7!|b-!#9\Y!s+$!#9R/S5TQ2?Q1:Q3eO2S5Ug01SaS5V!#g#,5WO6S5X!}D/g01U7S5Y!}L'!$Up-!#OM&!#a3&e!#d,$Q5H!vW%5I!$V\,O!#5%$F!#;&S!w},!#:y7kQ1>Q2fO2S5Z!s:&5:!s+$;Q4lO3S5[!#:u%\!#:u%S5]!sl3!sa+!su&!v@$^!su4!sC%bO2S5_O3Q4mO3S5`O3S5aO3S5b!#;|1O3!#;{2!#<%,4O2S5c!#G,-S5df!#<M05O2S5ef3!sJ,O4S5f!#3jAg01UQS5g!#;SU!#3l:iO2S5hO3S5i!}O&!~9'!~/HLQ!s^'!#Q9+5j!#4GD!#3jB4wQ5i!#I,`!#=yFy!u&+k!sVByQ3KQ5h!#Hl,l!tf+!wWW!#Hj%!vd'4zO3S5m!wAOm!#6J'!wA-nO7O8S5o!#6TPi2G4__x4!s4$Gi2H4__x5!s4$!t@$!s%/!#37&f0!#IA%!{U$pO2!#@A$!#I8%5pO2S5q!#@\$rO2!#J9%!#IQ$J!{e%sO!$>W+f5O2Q1Df5f6!#>G$t!t7,3!#J--4!sE%uQ1_f5!st&!sY&v!#7{+vQ1JO!#8:%w!#7|3!#8&<G!s+$Hf0!#7o0i!#@?,!#5i&mO2S5x!#Jp+9fa!#6$$!#7f$4!#7lRQ5UQ5WO6O@i2I2A!wr%IQ3nQ3tQ40g01V5S5y!wL$RQ1>Q3sO2S5z!s1$j!wr$>g01VQ!#dj%d!u&+p!#rX/!#zN$p+01R!#i'_!#7]9g01X0S5{!s1&Y!s-%Y:!#@['|Q!#6`$o!#KQ3!#6Q'!#BJD!#3EFL!#ULa\!t4BY!#A?:!sw`!#Kv'!#APR!}[-!#T4$f2O3S5}Q1@Q4]Q1Df!#SS%Q1@Q5DQ5Q!#@|B!{l/Q5xp+01jf!yU$fO5!{K-!#`va!z<W!#fo8Q!#f`+!#QXU!#eI-!#dt>!wA-@S5!#`$'@Q5Cf1O2Q!#dV6S60f0Q1z!#D?+w!#dYn!va:!#L|:!#c/$!#xB$S61!#FC+g!#c/4i!sL&!#c2263!#Me7!~u;Q5[!~Q7S64!x',u!~Tf!#=h'!~TC!#_CJ5A!#Kt/S65!#KwW!#Pt/}Q!#^&$5E!#K:KS66f0!#K#/!#]o+0O2S67!yq,afz!#Tk/!#K/k!#8~e!y+3{!s+$|!#]:+!#8b;?!y4aY!y4$!#6[&S68!xm+6!x>JQ!#6\-0f1O3Q5}!w|5f0Q62Q4M!#>K$!~CfO<Q3cg01YX!$1<769O6Q3nQ3uQ3~Q41Q2bQ2e!$%'+2eO!$${&23O2S6:!$$nA2eQ23!$UK&!sX$;!$$n~!$$nN!t]%<!~A+!#zG96:!$+hpeQ!$+`'3!$&B$6=!vc:!vZ$6;!$+S%!$+H~!$+HD6<Q3KQ!$+=D6=!$+=jQ4BQ4D!$'a&e!$'a&O2Q!$'Y-!$=O33k!$'O+O!#jH^!vNa4<Q4PQ4!yuD1A!u1$JO!$3gg!uf`5~Q60f0Q20!vu+ft!#|s~!#|s%!#e>T!#6<&>Q!#>1-!#e;,!s1$!wv&f3!#X{&t!#Xq0O4!#>bf!#XH$pO2S6>!#8_'?!#JFZ!#f^S6>O3O3S6@!#fK:!#?JXQ!#>a$|!$s3+Q67!y,,^fw!#>Ty5GQ!#b80!#Ti'!%7J1Q3r!#a|3V!#a|r!#?K5!#at35^O3Q5`O3!#?V&!sX%5]!#`p=!#`Q,5e!z_,SQ1>f6O2S6Af6!ziQ!#[}95j!#7}A@!#`5/!#FiD!{AE!#]bb!#GJ$!#]T'!#\t$!{&VG!s+$Hi2J4__x6!s4$J!xO65YQ5r!#lV+s!#\k$!#\T+f6O3Q!#\105!~M$BQ5vO2Q!#[ZV!s+$Jf0!|m-!#[jCkO2!}7,9fY!#DB$!|d%4!|pAi2K7__sat1!#9Z$K!}%1!#[r+L2A!sq%LQ3nQ3vQ3}!#D4&g!#D4,gO!$F1-2!$s;,6CO1S6DO2S6E!#DIBgQ6D!#DI%!sX%F!#DI~!#DIN!t]%G!#@zCE!#DIpg!#DI'6D!#DI%H!vc:!vZ$6F!#DI~!#DILG!#DIIH!#DIxg!#DI+g01[4!#DK+!$ZD7!#DM+K!$V,$!sS?O6e!#B2h:!t/+fl!#B2h!thD!#B6X!#^El[!#@ZI!#NM%8O2O3S6I!#@W:!zBAI!#~F1!#_WF!#_T'f1!#8N'28O2S6J!#~%'!$8w%28O2!$BR2!$EM+26!xL,o!xL0!#AOl!#A:%!t5&g01\KO2S6K!td$eQ5!$P`&3dO2e!#Aw+5JQ5T!sc&3!#3H$UO1S6LO2S6M!sc'!#8P$!#BU56K!#B?/X!#B?o!$Dd&]YS6N!#B5&^!#Z]%!#}P'n!#B@$4q!wW$!#Bm2^Q!#}G+6O!#aC-P!#BT9tO4S6Q!#B-Y!{8GvQ4z!#vJ1!z{G!#ks,!#zC|!#}#I5LQ3K!#d-+!t`-!v6W!uV&!v<'5MO3S6R!tWH!s[%6R!#z=4!$1cWGQ!#D$11AQ57f0!{H%6Jf!%8:+CQ1Df3!#xq$!#D&+2!~h%6B!#xm'6!%-@$!#Db$!#D0F!#x^>!#3K&9!#Cc$!#My-!~~;Ki2M!#Cc%!ux%M!#3=/!}}+3d!u[&M!}}0!~[+O>i2N2A!t5%NQ3nQ3wQ3|!#D,&iQ2cQ2jQ2mQ2t!#?RTR!s}$!#ALWi!#^o+l!#AL%S!#AL9!%8p$s!#AL~!#ALK3L!#ALIS!#ALxi!#^o,3bQ1=Q2LQ1=!$s$/fQ1^Q5HO!$re,`O2S6TO3!%_\-!%~970O2S6U!%sf%!s3$VO7i2O1!%9t$OQ5y!%FH+aO1!tJ+!tG%!t,=6UQ6VO7!sl%p+01GQ2LfLO6!se,e!se>2M!$so%2LO2S6WO7!#af+f!s^A6WQ5HQ6Tf0!yM&!$f?1cO1O2S6XO1S6!~o%BQ2>Q6X!s>%Z!#ub%!$p&$S6[Q!#ub'a!#ub4c!$Yk66\!z]<61Q63Q!$cTT!uA&6YQ6ZQ6[Q!t1D!#F=7N!vX,fh!#aJm!te;!#yd@!#y>&]!w$,i!w$5k!w$8^!#b0>!~P3!$Pt[5@!#`WJvO3S6_Q3K!#Fs754!$O<N!$O$-f!$bX$_f0f!z\$`!#FQ2!$4v,!#X>$!#F]7A!#Fc+JQ2M!xu-kO4!xu-!#xfr!znZBQ!$Pi,l!$Pi5l!#zy+!$dP$!$Pif!$PfJbO2O2S6a!$Pf+6b!w=&!#Gs,!{zS6]Q!{<7Q5PQ!$J50oO!$J54o!v-,|!|C$!$J5x!$J2%6TO2S6cQ!$J,'`O2S6d!#KA7!%rX0!$I~+2M!zl$6a!#@^%b!sM,!#K^3!y\M!#aK1!#K,'5a!#fS$!#Jm/!$GBC!#ee[_!#ee:5o!#d/Z!uQ3!#cv'6`!#co&!$A-&4O2S6eQ1Df4f5!#Fw,59Q1_f4Q5sO2S6f!#Fz+f!#FzQ!#d+$!#G$2j!|9,!#3h/:p+01f!zO0!#Fr%!s+$Mi2P!#Fx%!v#%Pi2Q!s7&!#:@$Qi2R!s7&!se%R!zR06cQ6d!#d#$S2Zi!s<$S!#@@+fLO6Q3lei2T2A!{X%TQ3nQ3xQ3{!#G>&h!#dE,h!#dE/kO1S6gO2S6h!#d8BhQ6g!#d8&!sX$i!#d8~!#d8O!t]$j!#FCCh!#d8ph!#d8+g!#Ij%k!vc:!vZ$6i!#d8~!#d8Lj!#IjIk!#Ijxh!$%[8!&'X,!#Fs146!x_$T!$G?$^E!%P9%^e!#:L$1Q1BO4i2U1ipB012U!#dj+CQ!%%\`!#E1+G!tn,!#E1o!$#Uv!#8k1!#\r%_Q4p!$8{<!$Z2/!s+/tf5!$z;,!s2/!$zS0!sa55c!sa<5!$%315!#y]+5!#yH0O!$%5a!$W[$!$%5$qO2S6l!{]&S6m!#]WB!#_,H6lO3Q4w!s7'!t9%6O2!$hc,5O1!#g]$n!tK+o!$&ZZ!$hV87O6S6p!#IDI6nO3S6q!#i9:!${+$!#=_Z!#IZ3!s%'6e!%ok'f2!$Wc$_!#]Q$S6r!${9$7!#Im%!sA$!#=s&!#J/+5u!$D'6!#zeH@f0Q2=!%n;%oO1Q2E!%n95oO!%qD%!~J+RfVfk!#z^/!$+t~!$+t'!#5c,!#E&+4HO!$+z1!&:y,!$+{m!#3F7!$fn%gO2S6sQ5b!$+v0!sM+6s!#ia+!$,1=!s+56Af8!#3$,4!#3oM!$,h$7O2!sh0!#3v-3!#3v18!s`08!s`1!$-I~Q!},&!$-IM!#4UC!#3R,!$cL$!}q`Ji2V4__x!#]q$Vi2W4__x8!s4$WQ!yC;!$,u01_!$bt&!#I2&AQ1B!&bT$!~a'3!&c@$_f7f8O2!$c^-6O2Q1Df6f7O!#iL/4!#Uc-!~z&_f6Q1aO2S6t!#If+t!#If$4!#If5!$-xO!s+$V!s+$Wf0!#3B%j!#3B'!#j>:!#3Z1j!#3Z39fMfQp+01eO<!w^$4!#3/9!#J`%!s+$P!#3A0!$/4&Q3mei2X2A!#4#$XQ3nQ3yQ3zg01`E!t3$p!%YZ$oQ3!%UB$f}!#ER_!#Wd0j!#Wd5!#M@+fw!#M3$!#Wdx3d!#WI'!#WF4!$[$R!#ZE1!#WF<mO!#WF4m!uh,!ux$i!#WF~Q3pO2S6u!#WF+^O2S6v!#WF0g01agS6w!%gF%aO1!vN-!~g%!}A%!},$3d!#se$Df0Q6MO2O2g01c6p!%fc$g01dUS6!%[g$AQ5H!#`;$yQ1Df1Q1_Q5HQ!#}B$zO2S6{O2Q1@Q!sF11JO2S6|!#\J$}g01e<S6~Q6yQ6{!sQ3>f!%D>$=Q1JO1S70O2S71!tb$eeS72Q6yO1Q2n!#4-&D!sY0D!s=&7!uF$1f0O2O1i2Y1y!sH$Y!sN%S73f1f1!#R/$f1O2Q6zQ71g01fC!#5:6_!t20!s19_!sS&!sz$g01f!%z{$>g01gLQ1_!t[&4O2i2Z1m!s]$Z!wQ&5HQ5H!#Se%5HO2Q6LQ70g01h0!#P_%!t&&!s%$!tO92o!$W'&!{}&!sI'UQ1JQ43O<OBS74O<O6f0O4Q6}!#mY8dO1O2S75O1S7!&TB$BQ2>Q75!s>%!%_'&!%TI$S7!%_',b!#iW4d!#iW67!#3x=!#LP0!%39&!%-63!#@0&!$&s/n!$&s2_!$&s<_Q!%=367:!#@;9!#>z&!$N745cO4O4f4!#L3&>!#@L-!#?0D!$%^W!#K3,6CO2S7;!%$6227O2S7<O3O3S7=!$'B/!t&BvQ3K!t0&7=Q4<O3O!$'z~!$'z$7<!tkH7<!%#<1!$'zB5O!s@;6p!s@;!#M{98O6!sX<!unV7;!w[[;Q5i!w[/!t~:9O6O7!s$&!#DCZ!%8G%i2[4__p!sR%[i2\4__p!%%3$\!}V<!#8|%E!#9Q+5R!#fI&!#f?&!%5;%Yf6Q5Yf7Q5Yf8Q5Y!sb%!sF%Q1D!#Ox%Q56O!sW$f9!s-%!#fNM!%9:%!s+$[!s+$\f0!t8+!$K:+!#``$f=Q1~!#EU'!sH$!&co&!sH,24!sH1!$/?'!sH,9O!#i1+!#D/+!t2,!#OP-!#Df1nO!&Bu'!s$'!t6'O!tz4v!sE,p,1S!s@-r!s_-3]!s?,!&0i'!$LJ$!&e'$!vq%!#@_/!#@w+f=f;!#@k$!#@/$!#CU_i2]3Hx!#b>$]O3i2^2Hx!yf$^!#:S%!#@I'`O1Q3oQ6LO3eQ6uQ6vO6!#F@_!#9:/r!$_AL!s6'!#87'c!#870!#8;F!#\dhY!#\d2vQ5LO3S7!$`'&!$D~H4YQ4PQ!s[+!$9ac1C!#OF+1!%MR$_!%D-$O3Q1Af2Q6r!$95K!#N,$k!#ZI:k!|,%fNfR!#J}t9!#Fh'g01hUS7?Q18f0O2S7@!|O$Q7@!#F'%2>f!|H+!&,O/g!&,O9!vV$F!t2,3dQ!s{-!#HK$f2f1fCf1Q!#HB,Q!tS%1O2S7AO2S7B!sY$AQ6zO2S7C!~D%!s<,!#H9$7DQ6~Q7BQ7C!sB,71O2Q72Q7B!#Gm?73!sS$A!#E'%7A!#GK&Q!#Dr,7D!}B&76Q77Q78Q!#CbN!yU0!#CV%OQ!#Bb/!$FDD!#?[W}!#<kY4}!#AHg!%A4I!%5BL!~GF!udP5N!tI+!~ve!#:U$_f0!%Y8$7E!%oO$!#OY%7!%Ow$O!#>Y1!%69'1A!#3K$Q1Df3Q5qO!$EZK!#:i%!%+/'!|Q%=O2!#T^+!#:q%!#3Ie!s+$]O!#e`&!#:f'!#:P$O;Q!&8{$!&8n+F!s5$g!&ka0!$#]-!s=-!s]$!&bq<a!&_'646!#6C%aO!&[]:!s@%!&Y=$4!#B;%!s$'!u6$>f|Q5zQ!%%i$ze!#;,&!#;3%!s@'!&=F$!&2T&!&2G16ei2_3HGR!sw$_i2`3_H!t+%`!#Rp$n20110!s#$12!s/&i2a1!#bp$ai2b3_H!%v4$b!sX=!sS'c3_H!s3%c!sSEd2_!t4%d!sR?2!sR$e2M!#xG$ei2f3Hol!s_$fi2g3Hao!s3$g!sl+0!t@;h4Eout!s4$h!sTEi3Ei!%_r$i!sSEj2Lh!s2$j!uoEk2Lp!s2$k!sREl2Lw!s2$l!vCEm3HIN!sS$mi2n4HOUT!s4$n!u5Eo5Hstr!#Xe$o!tdEp3HP!#3t$p!sSEq3HHD!s3$q!sSEr3HPV!s3$r!sSEs2HW!s2$s!sREt2HS!s2$t!sREu3Hs!wh%u!w<Ev2HC!sR$vi2w2HM!s2$w!w9Ex2Z!zw%x!sRC!s+$S!sxEy2Zs!s2$y!sREz2C!zn%z!sRE{2C!v+%{!vYE|2C!zn%|!vXE}2Ev!sR$}i2~2H!$+q$~i302HRpB0130i312v'!s2$1i321!sU$3!#4o$Ui332s!~+$33i342hd!s2$4i352p!sP%5i361!t^$3!$wF$Zi372m1!s8$7o").
Qed.

Lemma RZ_st_head : forall m1 m w pv hd st i v v',
  RZ m1 m w pv hd st -> 0 <= i < hs -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  RZ m1 (wbytes m (zw (HD + 2 * i)) (Z_to_le_bytes 2 v)) w pv (arr_set hd i v') st.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflSlow6_1p ()) [] "#'Z9p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]S1=Q!s%$g0041g005OS1>Q!s%$g005mS1?f8f7f6f5f4f3O6g007HS1@g007cS1Ag008?S1Bf3O2S1Cg008]S1Df3g00UbS1Ep,2dsO1O2O2g00:YS1F!t'%;3S1Gf2g00;SS1Hg00<0S1I!ud$!u\&JQ1IQ16O1S1KO2S1LO2Q1Gf3Q1LO2O3f2Q1?f;f:f9!ts%O6Q!th$<NS1Mg00=WS1Nf;g00>dS1Op,1pO1!sz$3O1g00@2S1Pg00@QS1Q!s8$A0S1RQ1>f:!t}$BHS1S!s5&O7Q1@Q1MQ!sy&C`S1T!sy'JQ1P!s%$Q!u0%UQ!sm%9O2Q!sh%9!sh5DlS1V!sh-!s['8!s[+8!s[&g00F8S1W!s`'GIS1X!s`%p,2zpp,1Sf7!uu'HUS1Y!sQ$!sC$f7O4!s?%IdS1Z!s<,3!s<%K<S1[f<f;f7O3g00L[S1\!vs'O4O2!s$,Q1?f=g00N7S1]f<g00O?S1^g00PIS1_Q!uE'g00PfS1`Q1Jf7O2S1aO2!s<$QCS1bQ1Uf6!x/$;f:g00R@S1c!vB$f7f5O4f8O6f0!vG&=Q!x#3!w-'!vL&<O2S1d!vO&!s3$e!w//>Q!wl0UQ1dQ!sH4!wL7;!wL+;!x%+W!sV&!wB4:!wB$Q!w=%>!w#%:!w=$Q1Z!s7,3!s7$[f?f>!s4%\f=!w@$:!w-3!tk'?!u54!tk$=!tk+=!yn1?!uC4!ue-W!sH&!u54;!u5/?!t|%;!u5+!s7+!u5'@f?!s4%\f>!u7%!u5/Q1?fAQ1]f@Q1^Q!y+-Q!y#%;!sM$1Q!xw%:!xw$?f>Q!xr%=f;f9O4f<!xr-A!u{9?O2S1f!u~&!s3$g!v%/B!v%4fQ!sH+W!sH&!v%4>!v%/B!up%>!v%+!s7+!v%'CfB!s4%\fA!v6$>!v%1!t['C!y{9@!x6+@!y{1C!ti6?!ti/C!tX%?!ti+!s7+!ti'DfC!s4%\fB!tk%!ti,Q1?fEQ1]fD!wj9?!wj0>!wj$CfB!wj&Af?f=O4f@!wj-E!uW9B!uW+B!uW1F!uW6B!uW/F!uF%B!uW+!s7+!uW'GfF!s4%\fE!ud$B!uW/!t7'G!t76C!t7/G!s~%C!t7+!s7+!t7'HfG!s4%\fF!t9%!t7'Q1?fIQ1]fH!vf9C!vf0B!vf$GfF!vf&EfCfAO4fD!vf%!t}$I!t}6E!t}/J!tl%F!t}+!s7+!t}'KfJ!s4%\fI!u2$F!t},!sl'K!s[%G!sl+!s7+!sl'LfK!s4%\fJ!sn%!sl%Q1?fMQ1]fL!ui9G!ui0F!ui$KfJ!ui&IfGfEO4fH!ui%!tZ$M!tI%I!tZ+N!s7%J!tZ+OfN!s4%\fM!tg$J!tZ'!sV$O!sV%K!sV+PfO!s4%\fN!sX%O4!u0%QQ1]fP!u09K!u00J!u0$OfN!u0&MfKfIO4fL!u0%ZfQ!tD%M!tD+SfRfN!tD%Q!tQ$N!tD%!sC$TfSfO!sC%R!sE%O4Q1?fUQ1]fT!t_9O!t_0N!t_$SfR!t_&QfOfMO4fP!t_%[fVfUfQ!t1%U!t>$RO4g00SX!tQ$@Q1AQ!#B>%!#E&+U=S1h!s4$h!#BX-iO1S1jO1!s$,S1kp,2spO2Q1A!s0$Q1HQ!#C%%h!s%1!sk&l!s`'mO1S1nO2S1oO2O2S1p!t`-Bp,1S!s|$Q1_p,1S!ts2Q!tn0!t/%!tm$qO1S1r!tr/!s$&2S1sQ!t9't!t9'DQ1B!#?2'O2S1u!tA%!#?F,`Q1Jg0099S1v!#F6'S1wO2S1x!sx$S1yO2S1z!u6/!#:;'O2S1{!s{'!#:O'!sd$|!sd&}O2S1~!sd1V!sd+20!sd'!xv0Q!#Gl/!sp%2!sV$2!sp/g00WES23!su'!sr&!s7'Q1`g00XX!sq&!w+$4O1S2!|X$S25!vQ'26!tn1X!tn,7!tn'!s:&!wq4lO1S28!yJ+29O2S2:!u%&;O2S2<!u%2Z=S2=!|X$!t1%>!u,'!s;'Q1_g00[IS2?g00[iS2@!#J_$\IS2Ag00]jS2B!v?'!sj$CO1S2Dg00_HS2EQ!sD-S2FO2S2G!ve+HO2S2I!t_/`kS2J!t_-K!yQ$_Q!s;+!#:x$g00b6S2L!t+1MO2S2N!t++OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2W!#3,%pQ2WQ1?fZQ1]fY!~s9T!~s0S!~s$XfW!~s&VfTfRO4fU!~s%!sw%@Q1tQ2VQ1?f^Q1]f]!t$9X!t$0W!t$$\f[!t$&ZfXfVO4fY!t$%!sw%@Q1zQ2UQ1?fbQ1]fa!t$9\!t$0[!t$$`f_!t$&^f\fZO4f]!t$%!sw%@Q1~Q2TQ1?ffQ1]fe!t$9`!t$0_!t$$dfc!t$&bf`f^O4fa!t$%!sw%@Q22Q2SQ1?fjQ1]fi!t$9d!t$0c!t$$hfg!t$&ffdfbO4fe!t$$!sw&@Q26Q2RQ1?fnQ1]fm!t$9h!t$0g!t$$lfk!t$&jfhffO4fi!t$%!sw%@Q2<Q2QQ1?frQ1]fq!t$9l!t$0k!t$$pfo!t$&nflfjO4fm!t$%!sw%@Q2IQ2PQ1?fvQ1]fu!t$9p!t$0o!t$$tfs!t$&rfpfnO4fq!t$%IQ2PfQQ1\fwfvfuft!#=p%FQ1>!#DF%xO2Q1w!#<%%!s>-wO2Q!#6{+!sE4vO2!#5d,!sE+=Q2LfuO1Q2M!sZ0_Q2?Q2@Q1>Q2AfuO1O2O1S2XQ2E!s4%Q2!#A#&AQ1B!s=,1AQ2DQ2!{x%!s$&Q1?f{Q1]fz!vA9u!vA0t!vA$yfx!vA&wfufsO4fv!zI%!uJ-zO2S2Y!v+22Y!u}?y!u}>x!u}Cx!u}'ZQ2E!s4%!u}5x!u}/Z!u}1!tZ1{!wx;2Y!tr<y!trCy!tr'[Q2E!s4%!tr5y!tr/[!wo0p+01@Q1]f~!wr9y!wr0x!wr$}f|!wr&{fyfwO4fz!wr4}O2S2\!uf:\!uf<|!ufC|!uf']Q2E!s4%!uf5|!uf/]!wX=~!y4>}!tXC}!tX'^Q2E!s4%!tX5}!tX/^!w>2DQ1]p+01C!wA9}!wA0|O2O3p+01Bp+01A!wG%!x+$f}f{O4f~!wJ3!sN$!uX=!sE%!u[A!sJ&!u^%_Q2E!s7+!ua4!s@,!ud&_!w<3!tC'B!tCFB!tC'`!t%&B!tC<B!tC/`!w#0H!w#&G!w#8!sc%!w&-!vO&!w,%Fp+01E!w,,Dp!wB'@O4p+01C!w6+!uO'D!uOFE!uO'a!u5&E!uO<E!uO/a!{$4!t%4F!t%'b!sg&F!t%<F!t%/b!vP-L!vP&K!vP<F!vP3E!vP'!sE$I!vP,Hp!ve'D!vP%G!z`/!u54H!u5%!tp&H!u2<I!u2/!si1!sA$O1!vG+!s\-J!s\=J!s\'!uz&P!uz&O!uz<J!uz3I!uz'Np+01M!uz,!y-$!sZ$H!uz%K!uz%!th-L!th=M!th'g00cU!#jX&UO1S2cO1S2dg00e6S2eg00eaS2fQ2d!sL'!s%$2dO1S2gO1S2hO1S2iO1S2jO2S2kQ1DQ24Q1IQ15O1S2lO2S2mg00f9S2ng00f^S2o!tZ$fQ2?Q1Dg00g=S2pQ2dQ24g00g_S2q!sH$4O2S2rQ2jQ2lQ!s:&!sw$sO<S2tg00h9S2uQ!#K7$v!uv'DO2S2wQ2u!ul0OO1O2S2xO1!sN'?Q2x!u}&h^S2y!w'&L!vV%!}L%M!s3'!s>$S2z!s4'G!x:&LO2O2!#r7$!s+%g00iOS2{Q1JQ1nO2S2|!#R[&JO2S2}!sh'nO2!s?'o!si'S2~!s/&3!x='!s\$31g00j7S32g00jSS33!t,%f1O3pB0000i202HapB0120S34Q31Q3!u1+o!tq-!sF$5Q!to&KO2S36Q!td,K!td,L!td+37!s/'8!t#&!tO&K!tO,!tI'9!sH&2z!tA1:Q!w$%S!w$2SO2Q!vu2U!vu6f2Q2qg00k7g00k]!v8'O2Q2}eS3;O1S3<Q37f5Q!s3%=Q2~g00l>S3>g00l^S3?O1g00mJS3@Q!s3'jS3AQ1>!s3$nHS3B!s3+fS3Cg00oJS3D!s;&105S3Eg010TS3FQ3Fg0114S3Gg011TS3HQ1>g012?S3I!{$+3Jg012bS3KQ!s<&lO2S3LO4g013IS3MO7g013iQ!t6&Q3GO2S3Ng014Kf!up'15=S3Og015]S3PO2Q1FQ!s6$6=f0f2O2Q3PO3dg016iQ1>Q1Bf1O3O4S3Qi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q2mf0i247__arith!s<$4i256__sat6!s6$5i26!s6%4!s6$6S3Ri27!s9%2!s9$7i28!s6%3!s6$8!sO%i29!s<%5!s6$9!su':!s<%7!s6$:i2;5cstr0!s5$;i2<4cstr!s4$<O4O2g017HS3Sp,3memg018R!um$>g018oS3Tg019K!s9%O2S3UQ2dg019kg01;>S3Vp,1Sp,2spp,1p!#fk%2dsO6g01<Z!s_%!y}$BO4S3WO4S3XO3g01=:!sC&3XO3O3flQ1[p+01T!{5$!#3r$3Q1@g01=WS3Y!sB$O1Q1@p,3ROM!s6,g01>lS3Zg01@9S3!sl$PO1!{j$!sL%3Q1@Q3!s{$Tg01AUS3\!#a4%kO2S3]Q1kO3Q19g01B2S3^Q1FQ1;!v3%f0!zs$BKS3_Q1:O1S3`O3O1S3aQ!sP++01Vf1O1Q!sB%!||%i2=1x!}p$=!#A1/V!#:c%U!#:c;P!#:c2O!#:c&!v=%!#:c+R!sU$p+01N!#:c$QO6f0Q!vN%V!vN2W!s6$Q3ZQ!vD%S!vD%X!sB%!vD-WQ!v2,Q!u^2Y!u^4!uY1!t>-X!t>2T!t>%!tj$X!t>/X!t>>Z!t>>!vo&Z!vo&Y!vo<T!vo3S!vo'!us%!vo,Vp!w+'R!vo%UO6f0!uJ,Z!uJ2W!uJ%\p+01[!uJ/[!uJ>]!uJ@!t+-X!t+%!uT$\!t+/\!t+>^!t+<!vN&^!vN&]!vN<X!vN3W!vN'!u_%!vN,Zp!vc'V!vN%!#_A$!u8+Z!u8%_!tF$!u8/_!u8>a!u8>!sf'`!sf>b!sf:!uv&b!uv&a!uv<\!uv3[!uv'`!u2%!uv+^p!v3'Z!uv%!#a7$!tr%b!tr>e!tr:g01BmS3bQ!#P:-aO2S3c!s9$!#|{%!u9&e!u9<`O2O2S3d!u</_O2S3eO3S3f!$,hAp+01dO2S3g!#{@$!s6+h!$$+,Q3f!$$c7p+01cO2S3i!sc,!s6$j!sc3V!sc/f0!sU%!v{,bp!w8'^O4S3kO2O7S3l!sj$W!sj'!#y`2!vN%!#yc+Q3f!sB%!s>$4S3m!sA$Z!s>13S3n!s>$!zt$fQ3f!s>&Q!xL%d!u;$Q3k!sm&!#5E$!s$'i2>1zpB012>g01CKS3o!wm0d!wm<_!wm%p!wm/^O2S3qO3S3r!wm=3iQ!vn2r!wS<bO2!wP,b!vd%s!s`1!wP0Q3c!wQ3ap!}|']O4S3t!sk%u!wQ-r!wQ9`O6S3v!wT-r!w<+`O4S3w!wT'!s>/3S3x!wT,eQ3r!s>+y!wW&c!uB$Q3t!sp+zO2S3{O2S3|O2S3}O2S3~O2S40O2g01CfS41Q1UQ2dQ2eQ2f!s2%!#Hy%J!#E>$42Q2nQ!#Ms0Q2p!vl$J!#MU%1JO2S43!#N&$Q2rO<Q2vQ!#MC4aO1O2S44O1S45!#MF+!s7%6O2S47!#IE%_!#M/$48!#IH+_!#IH4a!#IH5S49Q2|Q30Q34Q35Q36Q38Q39Q!#JI'e!t&&:!t&,e!t&5g!t&8;Q3<Q37Q3=Q2~Q3>Q3?O1Q!#Io%Q!#Ij%Q!#Ie%Q3C!#HK+EQ3F!s%$GQ3HQ1>!#I+%!vY%<Q3KQ3JO4Q3MO7Q3NQ3Q!#G}$!#Gq$!#Gh%42f!#F7$!#GC$!#Fh$!#G_$7!#G2-!#G$-!#Fv$!#Fm$!#Fe&!x\&!#T-$2jO1S4=!xd%!#Sk%h!#y;$4>O1S4?O2S4@!xt9!x`'Q4=Q4?!x}&!sX%A!xt+45Q47Q48Q!wa>4:Q!v{pJQ!#M/'!t]%B!v{D@!v{iS4CO4g01EGS4DQ3TQ3UQ1Ug01FTQ!#J==S4EQ3WO4!sX&2dQ!s7&S4F!}d$GnS4GQ!#ZS$e!#5\=gQ3hQ3dQ3ep+01W!}@9b!}@%HO1S4I!}@-!s7$!zQ$K!|<&`!|<&L!|<,`!|<5b!|<8M!}@Bf!t&&N!t&,f!t&5h!sL&O!t,3P!}Ct!vj%O2S4Qg01ICS4RQ4Q!yPC1A!wL,!sh'!yb7S4S!yeSS4T!|S'IQ4KQ4LQ!vt>4NQ!v31p-0!uT$!v91g01IjS4UQ1>f!uc$V!vC'g01JHS4W!vH7g01JlS4X!vd9!v{FBO2S4YQ3Kg01KPS4!#Rk$3O2S4[!w%&g01L3S4\!ss7f3O6S4]O7Q3_Q3F!x@C4YQ4RQ!t$+S4^O8!x0;i2?4__x1pB012?i2@4__p!s4%@!va&1!$32%f0O2f!#d2%1B!v]%_!#F+,?!s+$@f0Q1y!}[+f|O3!x}5!xzS!xwB!#_a%IQ17O1S4`O2S4a!#_i+4`!#_i+HQ1J!s7$S4b!#_t'4c!s/'d!#_t/4`!#_t34e!#a?/!sk,!#_|%4f!~K6!}}'g!~K,h!~K5j!#3O7h!{;,4cf8!#_r$4i!{H,!#ZA&LWS4jQ3?g01M7S4kg01McS4l!sD%NLS4m!sR$UO2S4nQ!s?$Q!s:&!$TV%2S4o!s9'QO2S4pO3S4qO3S4rg01O5S4sO2!|b'O3S4t!|g-OaS4u!s{$!|m$2O2S4vf1Q!s;&!sA-!{_$wf3!#4W&O4S4x!s5/O4!#4j'!}H9!{gB!|n%2!#5%'yg01P?S4zg01PfS4{!sL$<!sO&4>O2O3S4|!#5D'!|t&!tJ:!~g:!}r:5O6S4}!u#@g01QIS4~!t[$[Q4|O3Q4Rg01QlS50!tz&11Q1m!w<$51!tw&!~oL!t$+!uo%QQ4yO3O3S52Q4RQ!t1,8O3S53!#3>&54O8!#3@<!#38&A4__x2!s4$Ai2B4__x!sB%B!#3L0!s%%FQ1>f!#|$&2O2S55O3Q1@f4!{r$_!sB+3O2S56O2S57!$<v&5!#G9$_f2!sJ$!#9f$f3!sB%9!}B1!#4C0A!s+$B!#4O+u!$%$+!#M0'22O2!#4f+fp+01@O!#4G$4i2C!#d{$!#4]$C!#4{WCi2D!sl%!sB%D!s+$!#59H!#;2B!w+,!~c$Q4k!~@'!~I&g01ROS5:!s1%S8Q!#HP&5;Q4oO3Q!~K$5<O3Q!~C25=!#??'!}{&vf1!}q-5>!}cC!|?;^!|B;4O6S5?!}@\!#;dFy!~K'4}!#<FQ!|[2<!|[+@!}M'!|DD!|<%!|-%i2E4__p!|P%ES5A!x<0!#{e&f0O2S5Bf!#{y-!|N%Cf4!#=&&!|&%!|D%D!{sB@!s+$ES5Ef0Q!$%l$k!$G~-Q21!s:&!#Ud%ftp+01g!{x'!{hX!#Ca&5FQ3bQ2oQ1U!s+$!$Gj$!#Xa6a!~<%GQ2?f0O1O2S5H!~H$i2F1n!vR$FS5I!|LB4aQ4dQ4eQ!#=514gQ!#<O0Q!#<H&!#4d/!{h94wO4S5J!{c[}!#7ZP!#:K&!$P]&2S5KO3S5LO3S5MQ4RQ!#8e6!#:`g6O6S5N!t}ByQ3KQ5K!#:8W5@Q4<O3!u;$3!|SW!#9a&!|Q&O!x/31@f!#Kr$_f0Q55O!$KU$!|Y$f5Q1Df2!#9f$P!|X&_Q5DQ1JO2!#9KK!|\'Q!$+d&p+01nO2Q20!|d,!s:$!|_,wp+01jO7!|_-!#9OY!s+$!#9E/S5RQ2@Q1:Q3eO2S5Sg01SaS5T!#f|,5UO6S5V!}A/g01U7S5W!}I'!$U`-!#ON&!#b#&e!#cu$Q5G!vT%5H!$VL,O!#4~$F!#:uS!wz,!s%'!#:o2mQ1>Q2gO2S5X!s:&5:!s+$;Q4nO3S5Y!#:k%Z!#:k%S5[!sl3!sa+!su&dO2S5\!su4!sC%cO2S5]O3Q4oO3S5^O3S5_O3S5`!#;r1O3!#3/2!#Ft,4O2S5af2!s;06O2S5bf6!#<>-cO4!#G]+!sL$5O2S5d!#GW/5e!#GKCg01UQS5f!#;jU!#4':jO2S5gO3S5hO3S5i!}i$!~S'!~IHK!sz4iO2S5j!v[$!#Qm/5k!#4wD!#4BB4zQ5h!#IM`!#>QF!u?%!xO$l!u5+m!saA5lQ3KQ5j!#60'S5n!tq+!w{W!#IC$!w,55lO3S5!zx$p!wpOp!#7;'!wZ-qO7O8S5r!#7EPi2G4__x4!s4$Gi2H4__x5!s4$Hi2I4__x6!s4$!#X}$!s%1!#4<&f0!#J9%!{t$sO2!#AC$!#J0,J!|r%tO2S5u!#Ah$vO2S5w!#K>%!sL'!}'$xO!$?Y+f5O2Q1Df5f6!#?V$y!tD,3!#K3-!$aQ$5zQ1_f5Q5xO2S5{!#9'+{Q1JO!#9B%|!#9/3!#95<G!s+$H!s+$If0!#Kc-!#92-i!#AW,!#7+&m!#K{-9fa!#7@$!#8r$4!#8~@i2J7__sat1!#`@$J!#97-Q5SQ5UO6O@i2K2A!xI%KQ3oQ3sQ40Q41Q2c!#pM+!s2$!#Y]%I!$ij,5}!#pZ$5~!#jd9cQ5}!#j[%5}O2!#pW4!#ja~!#ja:I!t]+!#n[G5~!#n[i4CO4Q!#jY'2c!#j#&Q4FO2Q!#iz-!#x'03iQ3j!#ip+S!#P[^!vYa4<Q4RQ4<!vQC1A!u1$JO!#r6g!#gOtQ!#g@+!#R4U!#f%-!#eT>!#6$,@S6!#F2'@Q5Bf1O2Q!#e66S61f0Q1}!xr+fx!#e9~!#e9%!#MXTQ!#CG:5YQ4q!#Ve462!#Ar7!z<&f2Q4xO4!#Vw-!#aY`!#>Z$g!#>Z`!#O'B!#AW%!#`>R5@!#Ly/S63!#L|W!#__5f2O3S64Q!#_1$5D!#LNKS65f0Q1{!#^v61O2!zK,bf{!#Uy/!#L@kQ5FQ!#Ks0!#=:'!#5e,`Q1JQ3g!#K_3T!#K_{!#Jz=!#Jf'5\O3Q5^!#Fb$!#JPF5af2!#Ic,66!#J/'5df3Q5c!#jBF!#IpoqO2S67!#Ht&!#Ij+!#Hti67!}@J!#GKb!|i%!#G/'!#FO$!|mVG!#F<$!#F4<!#EK'f6O3Q!#E$05tO2S68Q5{O2Q!#DX~!#DX-lO2S69!}`,9f]!#D[M!s+$!#DP;L2A!#9z$LQ3oQ3uQ3~g01V5S6!$NY$RQ1>Q3!ul$;!s1$l!vW$>g01VQ!#@d%d!u&+p!$8r/^p!$F4&N!#DA_1!#:-8g01X0S6<!s1&Y!s-%Y:!#_M&6=Q!#UR$!#:R4!}q+!#a<D!#:'FK!#:'a^!t4B[!#`1:!sw`!#jh'!#`BR!wW,64Q1@Q4_Q1Df!#r/%Q1@Q5CQ5P!#:=Bf!#_F,Q69p+01jfZp+01fO5!{?-!#AMa!z0X60Q61f0Q21!#a'+s!#C3n!td:!#C3:!$#t$!$=5$S6>!#c/+g!$#t4i!sL&?!$#w16@!#CtA!#CN94w!#:p-!#CNrl!#CN~!#;\,5oO3S6A!#C\:!#C/XQ65f0!#gO/!#7[+oO2!yR,]fv!#B:y!#6Vd!#A:16<!s+$=!#yR+!#6:;>!xoa[Q4z!#43+S6B!wT,B!wRI!zz'FQ1>f0f1O3Q64!#3v4f0Q6?Q4O!#;{$!}|fO<Q3cg01YX!$M-76CO6Q3oQ3vQ3}Q41Q2dQ2h!$EW+2hO!$EO-2!#Yl+O1S6DO2S6E!$EQA2hQ6D!#Yt%!sX%F!$EQ~!$EQN!t]%G!#VFB6E!$INphQ!$IF&6D!$F}$6H!vc:!vZ$6F!$I6%!$I'~!$I'D6GQ3KQ!$HxD6H!vMi!#]=$4F!#]@&h!#]@&O2g01[4!#]?+!$YH7!#]A+K!$UH$!sS?O6e!#]f_!#<t';!t/+fl!#<th7e!#Y,w!#\zl]!#:vI!$u^%9O2O3S6I!#W\W!s]&!#}W+!#^4F!#^1'f1!#lT'29O2S6J!#}:'!$7~%29!#|~2!#^R'f0Q27!xL,o!xL0!#;ll1!%Nj/g01\KO2S6K!td$eQ5F!#Ax%3dO2e!#WP+5IQ5R!sc&3dQ2?!%'b$6LO2S6M!sc'!#Mc$!#X-56K!#Wp/X!#Wpo!$Cy&]YS6N!#W]&\!#=L%!#|a'p!#Wh$4s!wW$!#X=2\Q!#|X+6O!#`a-P!#X,3!#Wp$wO4S6Q!#Wf}yQ5o!#tj1!z{G!#L:,!#x||!#{vI5KQ3K!#FX+!t`-!v6W!uV&!v<+LO3S6R!tWH!s[%6R!#x]4!$0tWGQ!z>/!{I%57f0O2S6S!{V$Jf!%7A+CQ1Df3!#vv$!#Y8+2!~k%68!#vy'68!#mc$2O2!#cWGGf0!#Y$<!#3N&9!#Cq$!#HA-!#3%:Ji2M!#vK%!u{%M!#3@/!~$+3d!u%%6M!~$0!~^+O>i2N2A!t5%NQ3oQ3wQ3|!#D,&jQ2eQ2kQ2mQ2t!#?UTR!s}$!#AOWj!#AO'2l!#AO%T!#AO9!%8+$s!#AO~!#AOK3L!#AOIT!#AOxj!#AO+Q3bQ1=Q2MQ1=!$r//fQ1^Q5GO!$ql,`O2S6UO3!%^c-!%}C7!|E$V!%rp%!s3$WO7i2O1!%90$OQ6:!%EO+aO1!tJ+!tG%!t,=6VQ6WO7!sl%p+01GQ2MfLO6!se,e!se>2N!$rS%2MO2S6XO7!#z]+f!s^A6XQ5GQ6Uf0!yM&!$eW1c!#_}$YO1S6Z!#<`%2?Q6Y!s>%[!#X5%!$oH$S6\!#X5+a!#X54c!$Y'66]!z]<6>Q6@Q!$blT!uA&6ZQ6[Q6\Q!t1D!#F@7O!vX,fh!#\7m!te;!#\7@!#[i&^!w$,i!w$5k!w$8_!#\4>!~P3!$P0[5?!#F~I4yO3S6`Q3K!#Fv754!$NPN!$N<-f!$/9$_f0f!z\$a!#FT2!$2{,!$AE$!#F`7A!#Ff+KQ2N!xu-kO4!xu-!#[Xr!znY5AQ!$O},l!$O}5l!#]k+up+01h!$O}f!$OzJbO2O2S6b!$Oz+6c!w=&!#Gv,!{zS6^Q!{<7Q5OQ!$IL0o!$IL5o!v-,x!|C$!$ILx!$II%6UO2S6dQ!$ID'`O2S6e!#KD7!%q_0!$I=+2N!zl$6b!#@^%c!sM,!#Ka3!y\M!#DI-!#b3-5_!#au$!#Jp:!$FLE!#G]:5k!#G`A`!#I'/!~t/r!#y+Z!u^35WQ5v!ve$a!~d&!$?@'4O2S6fQ1Df4f5!#G+,59Q1_f4Q5sO2S6g!#G/+g!#G/Q!s+$H!#G52j!|F,!#3u/:p+01f!z\0!#xi-Mi2P!#G,%!v#%Pi2Q!s7&!#:M$Qi2R!s7&!se%R!z_06dQ6e!#yJ$S2Zi!s<$S!#@M+fLO6Q3mei2T2A!{e%TQ3oQ3xQ3{!#GK&i!#dR,i!#dR/lO1S6hO2S6i!#dHBiQ6h!#dH&!sX$j!#dH~!#dHO!t]$k!#FPCi!#dHpi!#dH+h!#Iw%l!vc:!vZ$6j!#dH~!#dHLk!#IwIl!#Iwxi!#Iw,!$B_,!&&l,!#G$146!x_$T!$#n$^E!%OZ%^e!#:Y$1Q1BO4i2U1ipB012U!#dz+CQ!%%%`!#E>+H!tn,!#E>o!$>\v!#8x1!#]&%]Q4r!#sz<!#z7/!#zC05!#zC,!s2/!#z[0!sa55a!sa<5!$?q15!$71+!sM-!s$%!#ub`!$VL-rO2S6m!{]&S6n!$6c`!#\#&6mO3Q4z!s7'!t9%6O2!$h+,5O1!#gm$o!tK+p!#}-Z!$gw87O6S6q!#IQI6oO3S6r!#iI:!$zC$!$7e_@!zN66f!%o#'f2!$Uu$_!#]^$S6s!$zP$!&7b%f!sA$!#=s&!#J<+5z!$B;6!$8$H@f0Q2>!%mO%oO1Q2F!%mM5oO!%pX%!~J+RfVfk!$7v/!$B]~!$B]'!#5c,!#E7+4!%g3$!#iq,!&:5,!$Bdm!#3F7!$f7%hO2S6tQ5`!#3Q&!$$t2t!#iq+!$BrC!#34/bf8!#3$,4!#3oM!$fP$7O2!sh0!#3v-3!#3v18!s`08!s`1!#3}H!#GbZr!#Gb:!t6:!#4UD!#3R,!$a|$!$BX`i2V4__x!#]~$Vi2W4__x8!s4$WQ!yC;!#H}'!$b3$_!$a-&!#I2&AQ1B!&ak$!~a'3!&bW$_f7f8O2!$ap-6O2Q1Df6f7O!#iY/4!#Up-!~z&_f6Q1aO2S6u!#If+u!#If$4!#If5!#39NI!s+$V!s+$Wf0!#3B%j!#3B'!#jK:!#3Z1j!#3Z39fMfQp+01eO<!w^$4!#3/9!#J`%!s+$P!#3A0!$DW&Q3nei2X2A!#4#$XQ3oQ3yQ3zg01`!u#$ep+01dQ3pQ3qp+01`f}!#ER_!#Wq0j!#Wq5!#M@+fs!#M3$!#Wqx3d!#WV'!#WS4!$=`R!#ZR1!#WS<m!#WS5m!uh,v!x|$!#WS~Q3qO2S6v!#WS+^O2S6w!#WS0g01agS6x!%fg%aO1!vN-!~g%!}A%!},$3df0!},%0Q6MO2O2g01c6p!%f+$g01dUS6y!sS&5G!#`H$zQ1Df1Q1_Q5GQ!#}R${O2S6|!#T\$!sF11JO2S6}!#\W$~g01e<S70Q6zQ6|!sQ3>f!%Cc$=Q1JO1S71O2S7!tb%eeS73Q6zO1Q2n!#4-&D!sY0D!s=&73!$F|$0O2O1i2Y1y!sH$Y!sN%S74f1f1!#R/$f1O2Q6{Q72g01fC!#5:6_!t20!s19_!sS&!sz$g01f!%zD$>g01gLQ1_!t[&4O2i2Z1m!s]$Z!wQ&5GQ5G!$k}&GO2Q6LQ71g01h0!#P_%!t&&?Q2?!tO:2o!&+q&!{}&!sI'UQ1JQ43O<OBS75O<O6f0O4Q6~!#mf8dO!w8$6O1S7!#Br$BQ2?Q76!s>%8!#id%!%Sn$S79!|',b!#id4d!#id67:!#3x<!#LP0!%2Z&!s%+!w]0!#?d$!$'-/p!$'-2]!$'-<]Q!%<M67;!#@>@w!#@+/1!#?B14Q5aO4O4f4!s?44v!#?@F!$%~W!#KC-lO2S7<!$\^228O2S7=O3O3S7>!$'b/!t&ByQ3K!t0&7>Q4<O3O!$+B~!$+B$7=!tkH7=!tk$!uo%5O2S7?O!$+MJ5N!s@;6q!s@;!#N>98O6!sXR9!sX>!vSV7<!x@[!y?-7?O3!xK/!u1::O6O7!s$+!#EEZ!%8j%i2[4__p!sR%[i2\4__p!%$e$\i2]4__p!%$e$]!~f?1@Q6S!#:]$1_Q57!&5O%!#:#%!#gS%!%K^$7@Q5Wf6Q5Wf7Q5Wf8Q5Wf9Q5!&\s$Af3!%%;$Df!$/t$O2f:O!%sP'!#DqK!%9u%!s+$[!s+$\!s+$]f0!t9+!&c~'!&{r$Df=Q2!#iG+!#G5$X!sH4:O!#j++!#E&+!sF+!#PK/!#Ea1nO!&C+'O!#js/T!t431|!sE/O!sE4x!sE,p,1S!s@-s!s_-3]!s?,!&1J'!$Mo$7!&d7$!vr$!#Aw$!$TX+!#B%&=f;!#B'$!#A5$!#Dm_i2^3Hx!#cV$^O3i2_2Hx!yn$_!#;k%!#Aa'`O1Q3pQ6LO3eQ6vQ6wO6!#GX_!#:O/t!#9P2v!#9833!#9/4!#S%$a!#9o-!#Q]H!#]|h[!#]|2yQ5KO3S7A!#3v'!$FNF4[Q4RQ!s[+!$;1c1C!#P^+1!%N3$_!%Dg$O3Q1Af2Q6s!$:ZK!#OE$k!#[a:k!|J%fNfR!#L=t9!#H$'g01hUS7BQ18f0O2S7C!|O$Q7C!#GC%2?f!|H+!&-0/g!&-09!vV$F!t2,3dQ!s{-!#Ic$f2f1fCf1Q!#IZ,Q!tS%1O2S7DO2S7E!sY$DQ6{O2S7F!~D%!s<,!#IQ$7GQ70Q7EQ7F!sB,72O2Q73Q7E!#I,?74!sS$!$Y5&7D!#Hc&Q!#F2,7G!}B&77Q78Q79Q!#DzN!yU0!#Dk%OQ!#Cw/!$GlD!#=6V!$ch$!#=6U6A!#BPg!%A2I!$o1L!~GF!udP5M!tI+!~ve!#:U$_f0!%Yq$7H!%p4$!#Pq%7H!#>]+7!&x8%!#3=$Q1Df3Q5uO!$FqK!#:[2!|C%=O!$h2,!#:c%!#3;e!s+$^O!#fj&!#:X'!#:B$O;Q!&9N$!&9A+F!s5$g!&l#13i!&gD7!$%#-!s=,!$@x-!&_I346!#65%aO!&[{:!s@%!&Y[$46!#?_&!#>8%B012>f|Q6;Q!$er$ze!#:w&!#:}%!s@'!&=q$!&31&!&2|16ei2`3HGR!sw$`i2a3_H!t+%a!#Sz$n20110!s#$12!s/&i2b1!#cz$bi2c3_H!%vc$c!sX=!sS'd3_H!s3%d!sSEe2_!t4%e!sR?2!sR$f2M!y7%fi2g3Ho!$}j$gi2h3Hao!s3$h!sl+0!t@;i4Eout!s4$i!sTEj3Ei!%`E$j!sSEk2Lh!s2$k!uoEl2Lp!s2$l!sREm2Lw!s2$m!vCEn3HIN!sS$ni2o4HOUT!s4$o!u5Ep5Hstr!#Yo$p!tdEq3HP!#3f$q!sSEr3HHD!s3$r!sSEs3HPV!s3$s!sSEt2HW!s2$t!sREu2HS!s2$u!sREv3Hs!wh%v!w<Ew2HC!sR$wi2x2HM!s2$x!w9Ey2Z!zw%y!sRC!s+$S!sxEz2Zs!s2$z!sRE{2C!zn%{!sRE|2C!v+%|!vYE}2C!zn%}!vXE~2Ev!sR$~i302HipB0130i312HR!s2$1i322v'!s2$2i331!sU$3!#;2$Ui342s!~+$34i352hd!s2$5i362p!sP%6i371!t^$3!#qm$Zi382m1!s8$8o").
Qed.

(* [comment removed for export] *)
Lemma RZ_st_strm : forall m1 m w pv hd st st' (o : Z) (n : nat) v,
  RZ m1 m w pv hd st ->
  zsl_scalars DPImg.psegs (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) strm zp S st' ->
  cs_input st' = cs_input st -> cs_out_rev st' = cs_out_rev st ->
  Z.of_nat (length (cs_out_rev st')) + cs_avail_out st' = OLEN0 + AV0 -> 0 <= cs_avail_out st' ->
  0 <= o -> o + Z.of_nat n <= 112 ->
  RZ m1 (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) w pv hd st'.
Proof.
  intros m1 m w pv hd st st' o n v HR Hz' Ein' Eor' Esum' Hao' Ho0 Ho1.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  mappedF 6%nat M6. pose proof HM as (_ & _ & _ & _ & HGR).
  unfold RZ.
  split; [apartF 2%nat 6%nat A2; apply cells_write_other; rewrite ?length_Z_to_le_bytes; try lia; exact Cw|].
  split; [apartF 3%nat 6%nat A3; apply cells_write_other; rewrite ?length_Z_to_le_bytes; try lia; exact Cp|].
  split; [apartF 4%nat 6%nat A4; apply cells_write_other; rewrite ?length_Z_to_le_bytes; try lia; exact Ch|].
  split; [exact Hz'|].
  split; [apartF 6%nat 8%nat A8; unfold zsl_input in *; rewrite Ein', Ein in *; apply cells_write_other; rewrite ?length_Z_to_le_bytes; try lia; exact Zi|].
  split; [apartF 6%nat 7%nat A6; unfold zsl_outA, cs_output in *; rewrite Eor'; apply cells_write_other; rewrite ?length_Z_to_le_bytes; try lia; exact Zo|].
  split; [apply (RZmisc_eqo m1 _ st st'); [| exact Eor'];
          apply RZmisc_st; rewrite ?length_Z_to_le_bytes; [exact HM | lia | lia | intros x Hx; apply in_GDo; lia | lia | intros x Hx; apply HGR; apply M6; lia]|].
  unfold CST. rewrite Eor' in Esum'. rewrite Ein', Eor'. repeat (split; [first [assumption | lia]|]). lia.
Qed.

Lemma BR_st_strm : forall m X (o : Z) (n : nat) v,
  BRm m X -> 0 <= o -> o + Z.of_nat n <= 112 ->
  BRm (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) X.
Proof.
  intros m X o n v HB Ho0 Ho1.
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply BR_st_far; rewrite ?length_Z_to_le_bytes; [exact HB | lia | lia | apartF 1%nat 6%nat A; lia | apartF 5%nat 6%nat A; lia | intros x Hx; apply in_Fd; lia].
Qed.

Lemma BR_st_prev : forall m X i v,
  BRm m X -> 0 <= i < ws -> BRm (wbytes m (zw (PV + 2 * i)) (Z_to_le_bytes 2 v)) X.
Proof.
  intros m X i v HB Hi.
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply BR_st_far; rewrite ?length_Z_to_le_bytes; [exact HB | lia | lia | apartF 1%nat 3%nat A; lia | apartF 3%nat 5%nat A; lia | intros x Hx; apply in_Fd; lia].
Qed.

Lemma BR_st_head : forall m X i v,
  BRm m X -> 0 <= i < hs -> BRm (wbytes m (zw (HD + 2 * i)) (Z_to_le_bytes 2 v)) X.
Proof.
  intros m X i v HB Hi.
  pose proof region_facts as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply BR_st_far; rewrite ?length_Z_to_le_bytes; [exact HB | lia | lia | apartF 1%nat 4%nat A; lia | apartF 4%nat 5%nat A; lia | intros x Hx; apply in_Fd; lia].
Qed.

Lemma BR_st_frame : forall m X (b : Z) bs,
  BRm m X -> sp - 336 <= b -> b + Z.of_nat (length bs) <= sp ->
  BRm (wbytes m (zw b) bs) X.
Proof.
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
Proof. scalar_head (dsl_upd_ins_h DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_block_start : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 152)) (Z_to_le_bytes 8 v)) (set_block_start s v).
Proof. scalar_head (dsl_upd_block_start DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_match_length : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 160)) (Z_to_le_bytes 4 v)) (set_match_length s v).
Proof. scalar_head (dsl_upd_match_length DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_strstart : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 172)) (Z_to_le_bytes 4 v)) (set_strstart s v).
Proof. scalar_head (dsl_upd_strstart DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_lookahead : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 180)) (Z_to_le_bytes 4 v)) (set_lookahead s v).
Proof. scalar_head (dsl_upd_lookahead DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_insert : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5932)) (Z_to_le_bytes 4 v)) (set_insert s v).
Proof. scalar_head (dsl_upd_insert DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_prev_length : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 184)) (Z_to_le_bytes 4 v)) (set_prev_length s v).
Proof. scalar_head (dsl_upd_prev_length DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_prev_match : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 164)) (Z_to_le_bytes 4 v)) (set_prev_match s v).
Proof. scalar_head (dsl_upd_prev_match DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_match_available : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 168)) (Z_to_le_bytes 4 v)) (set_match_available s v).
Proof. scalar_head (dsl_upd_match_available DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_sym_next' : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5900)) (Z_to_le_bytes 4 v)) (set_sym_next s v).
Proof. intros m s v HB. apply (BR_st_sym_next DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc Fd mem S p PBL BRH_d HFS_d). exact HB. Qed.
Lemma BR_st_pending' : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 40)) (Z_to_le_bytes 8 v)) (set_pending s v).
Proof. intros m s v HB. apply (BR_st_pending DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc Fd mem S p PBL BRH_d). exact HB. Qed.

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
Proof. intros m s t i v HB Hi. apply (BR_st_fc DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc Fd mem S p PBL BRH_d HFS_d); assumption. Qed.

Lemma BR_st_pb' : forall m s (a i c : Z),
  BRm m s -> a = PB + i -> 0 <= i < PBL ->
  BRm (wbytes m (zw a) (Z_to_le_bytes 1 c)) (set_pending_buf s (arr_set (ds_pending_buf s) i (wrap8 c))).
Proof. intros m s a i c HB Ha Hi. apply (BR_st_pb DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc Fd mem S p PBL BRH_d); assumption. Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac di_scalar BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply RZ_st_S; [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia] | dsred; exact HS3 ] ].

(* [comment removed for export] *)
Lemma DI_st_ins_h : forall m1 m X v a, DI m1 m X -> a = S + 128 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_ins_h X v).
Proof. di_scalar BR_st_ins_h. Qed.
Lemma DI_st_block_start : forall m1 m X v a, DI m1 m X -> a = S + 152 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_block_start X v).
Proof. di_scalar BR_st_block_start. Qed.
Lemma DI_st_match_length : forall m1 m X v a, DI m1 m X -> a = S + 160 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_match_length X v).
Proof. di_scalar BR_st_match_length. Qed.
Lemma DI_st_strstart : forall m1 m X v a, DI m1 m X -> a = S + 172 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_strstart X v).
Proof. di_scalar BR_st_strstart. Qed.
Lemma DI_st_lookahead : forall m1 m X v a, DI m1 m X -> a = S + 180 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_lookahead X v).
Proof. di_scalar BR_st_lookahead. Qed.
Lemma DI_st_insert : forall m1 m X v a, DI m1 m X -> a = S + 5932 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_insert X v).
Proof. di_scalar BR_st_insert. Qed.
Lemma DI_st_prev_length : forall m1 m X v a, DI m1 m X -> a = S + 184 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_prev_length X v).
Proof. di_scalar BR_st_prev_length. Qed.
Lemma DI_st_prev_match : forall m1 m X v a, DI m1 m X -> a = S + 164 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_prev_match X v).
Proof. di_scalar BR_st_prev_match. Qed.
Lemma DI_st_match_available : forall m1 m X v a, DI m1 m X -> a = S + 168 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_match_available X v).
Proof. di_scalar BR_st_match_available. Qed.
Lemma DI_st_sym_next : forall m1 m X v a, DI m1 m X -> a = S + 5900 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_sym_next X v).
Proof. di_scalar BR_st_sym_next'. Qed.
Lemma DI_st_pending : forall m1 m X v a, DI m1 m X -> a = S + 40 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_pending X v).
Proof. di_scalar BR_st_pending'. Qed.
Lemma DI_st_pending_out' : forall m1 m X v a, DI m1 m X -> a = S + 32 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 (PB + v))) (set_pending_out X v).
Proof. di_scalar BR_st_pending_out. Qed.
Lemma DI_st_pending_out : forall m1 m X v a pv, DI m1 m X -> a = S + 32 -> pv = PB + v ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 pv)) (set_pending_out X v).
Proof. intros m1 m X v a pv HDI Ha ->. apply DI_st_pending_out'; assumption. Qed.

Lemma DI_st_pb : forall m1 m X a i c c', DI m1 m X -> a = PB + i -> 0 <= i < PBL -> c' mod 2 ^ 8 = c mod 2 ^ 8 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 1 c)) (set_pending_buf X (arr_set (ds_pending_buf X) i (wrap8 c'))).
Proof.
  intros m1 m X a i c c' (HB & HR & HS3) Ha Hi Ec.
  rewrite (Z_to_le_bytes_mod_eq 1 c c') by (change (2 ^ (8 * Z.of_nat 1)) with (2 ^ 8); symmetry; exact Ec).
  split; [apply BR_st_pb'; assumption|].
  split; [dsred; subst a; eapply RZ_st_PB; [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia] | dsred; exact HS3].
Qed.

Lemma DI_st_fc : forall m1 m X a t i v v', DI m1 m X -> a = S + toff t + 4 * i -> 0 <= i < tsize t -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 2 v)) (set_tree_fc X t (arr_set (tree_fc X t) i (wrap16 v'))).
Proof.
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
Proof.
  intros m1 m X a i v v' (HB & HR & HS3) -> Hi Ev.
  split; [apply BR_st_prev; assumption|].
  split; [dsred; apply RZ_st_prev; assumption | dsred; exact HS3].
Qed.

Lemma DI_st_head : forall m1 m X a i v v', DI m1 m X -> a = HD + 2 * i -> 0 <= i < hs -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 2 v)) (set_head X (arr_set (ds_head X) i v')).
Proof.
  intros m1 m X a i v v' (HB & HR & HS3) -> Hi Ev.
  split; [apply BR_st_head; assumption|].
  split; [dsred; apply RZ_st_head; assumption | dsred; exact HS3].
Qed.

Lemma DI_st_frame : forall m1 m X (a : Z) bs, DI m1 m X -> sp - 336 <= a -> a + Z.of_nat (length bs) <= sp - 128 ->
  DI m1 (wbytes m (zw a) bs) X.
Proof.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  split; [apply BR_st_frame; [exact HB | lia | lia]|].
  split; [apply RZ_st_frame; assumption | exact HS3].
Qed.

Lemma BR_set_strm' : forall m X c, BRm m X -> BRm m (set_strm X c).
Proof. intros m X c H. exact H. Qed.

(* [comment removed for export] *)
Lemma DI_st_strm : forall m1 m X st' (o : Z) (n : nat) v,
  DI m1 m X ->
  zsl_scalars DPImg.psegs (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) strm zp S st' ->
  cs_input st' = cs_input (ds_strm X) -> cs_out_rev st' = cs_out_rev (ds_strm X) ->
  Z.of_nat (length (cs_out_rev st')) + cs_avail_out st' = OLEN0 + AV0 -> 0 <= cs_avail_out st' ->
  0 <= o -> o + Z.of_nat n <= 112 ->
  DI m1 (wbytes m (zw (strm + o)) (Z_to_le_bytes n v)) (set_strm X st').
Proof.
  intros m1 m X st' o n v (HB & HR & HS3) Hz Ein Eor Esum Hao Ho0 Ho1.
  split; [apply BR_set_strm'; apply BR_st_strm; [exact HB | lia | lia]|].
  split; [dsred; eapply RZ_st_strm; eassumption | dsred; exact HS3].
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition HREGS (R : bvmap 5 word) : Prop :=
  getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 21 = zw (S + 5888) /\ getr R 22 = zw (S + 212)
  /\ getr R 27 = zw (S + 2504) /\ getr R 20 = zw 65535 /\ getr R 23 = zw 18446744073709551615
  /\ getr R 24 = zw 262 /\ getr R 26 = zw 3.

Lemma HREGS_via : forall R R' L,
  HREGS R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [8; 2; 21; 22; 27; 20; 23; 24; 26]%bv = true ->
  HREGS R'.
Proof.
  intros R R' L (A8 & A2 & A21 & A22 & A27 & A20 & A23 & A24 & A26) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & X21 & X22 & X27 & X20 & X23 & X24 & X26 & _).
  unfold HREGS. rewrite !Hfr by assumption.
  repeat split; assumption.
Qed.

(* [comment removed for export] *)
Definition LOC (m : word -> option byte) : Prop :=
  cell DPImg.psegs m (SP + 16) 8 flush /\ cell DPImg.psegs m (SP + 8) 8 4294967295 /\ cell DPImg.psegs m SP 8 4097.

Lemma LOC_DI : forall m1 m X, LOC m1 -> DI m1 m X -> LOC m.
Proof.
  intros m1 m X (L1 & L2 & L3) (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _) & (_ & _ & _ & _ & Eout & Hao & Hol)) & _).
  pose proof region_facts as (Hsp & _).
  unfold LOC. split; [|split];
    (eapply (cell_agree_out DPImg.psegs (GDo (ds_strm X)) m1 m); [exact HAG | intros x Hx Hin; exact (out_GDo _ _ Hin ltac:(lia) ltac:(lia)) | lia | cbn; lia | assumption]).
Qed.

(* [comment removed for export] *)
Definition HPINS : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (21, EAdd (EVar 32%nat) (ELit 5888)); (22, EAdd (EVar 32%nat) (ELit 212));
   (27, EAdd (EVar 32%nat) (ELit 2504)); (20, ELit 65535); (23, ELit 18446744073709551615); (24, ELit 262); (26, ELit 3)].

(* [comment removed for export] *)
Definition HPINST : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat);
   (20, ELit 65535); (23, ELit 18446744073709551615); (24, ELit 262); (26, ELit 3)].

(* [comment removed for export] *)
Inductive skind :=
  | KInsH | KBlockStart | KMatchLength | KStrstart | KLookahead | KInsert | KSymNext | KPending
  | KPrevLength | KPrevMatch | KMatchAvailable
  | KPendingOut (off : Z)            (* [comment removed for export] *)
  | KPb (i c' : Z)                   (* [comment removed for export] *)
  | KFc (t : tree_id) (i v' : Z)     (* [comment removed for export] *)
  | KPrev (i v' : Z) | KHead (i v' : Z)
  | KFrame.

(* [comment removed for export] *)
Lemma DI_eqst : forall m1 m s1 s2, DI m1 m s1 -> s1 = s2 -> DI m1 m s2.
Proof. intros m1 m s1 s2 H <-. exact H. Qed.

End Walk.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma cell_write_same_at : forall M a b (w : nat) v,
  b = a -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell DPImg.psegs (wbytes M (zw b) (Z_to_le_bytes w v)) a w v.
Proof. intros M a b w v -> Ha Hw. apply cell_write_same; assumption. Qed.

(* [comment removed for export] *)
Lemma pb_read2 : forall segs mem P n (t : arr) i a,
  cells segs mem P 2 2 n (arr_get t) -> 0 <= i < n -> 0 <= arr_get t i < 65536 -> a = P + 2 * i ->
  exists bs, rdn segs mem (zw a) 2 = Some bs /\ bytes_le_to_Z bs = pb t i.
Proof.
  intros segs mem P n t i a Hc Hi Hr ->. unfold pb. rewrite Z.mod_small by exact Hr.
  apply (cells_read_small segs mem P 2 2 n (arr_get t) i Hc Hi). cbn. lia.
Qed.

(* [comment removed for export] *)
Lemma szwrap32_u64_le : forall d k, - 2 ^ 31 <= d < 2 ^ 31 -> 0 <= k < 2 ^ 31 ->
  (szwrap 32 d mod 2 ^ 64 <= k <-> wrap32 d <= k).
Proof.
  intros d k Hd Hk. rewrite (szwrap_small 32 d) by lia. rewrite wrap32_mod.
  destruct (Z_lt_le_dec d 0).
  - rewrite <- (Z.mod_add d 1 (2 ^ 64)) by lia. rewrite (Z.mod_small (d + 1 * 2 ^ 64)) by lia.
    rewrite <- (Z.mod_add d 1 (2 ^ 32)) by lia. rewrite (Z.mod_small (d + 1 * 2 ^ 32)) by lia. lia.
  - rewrite !Z.mod_small by lia. lia.
Qed.

(* [comment removed for export] *)
Definition dfF (w hd fc fdc : arr) (f : nat) (x : Z) : Z :=
  match f with 0%nat => wb w x | 1%nat => pb hd x | 2%nat => pb fc x | 3%nat => pb fdc x | _ => 0 end.

Lemma dfF_0 : forall w hd fc fdc x, dfF w hd fc fdc 0%nat x = wb w x. Proof. reflexivity. Qed.
Lemma dfF_1 : forall w hd fc fdc x, dfF w hd fc fdc 1%nat x = pb hd x. Proof. reflexivity. Qed.
Lemma dfF_2 : forall w hd fc fdc x, dfF w hd fc fdc 2%nat x = pb fc x. Proof. reflexivity. Qed.
Lemma dfF_3 : forall w hd fc fdc x, dfF w hd fc fdc 3%nat x = pb fdc x. Proof. reflexivity. Qed.

Definition dfFB : list (nat * Z) := [(0%nat, 256); (1%nat, 65536); (2%nat, 65536); (3%nat, 65536)].

(* [comment removed for export] *)
Definition dfVB : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6)].

(* [comment removed for export] *)
Lemma mm16_8 : forall x, (x mod 65536) mod 256 = x mod 256.
Proof. intros x. change 65536 with (2 ^ 16). change 256 with (2 ^ 8). apply mod_pow2_mod_pow2. lia. Qed.
Lemma mm32_16 : forall x, (x mod 4294967296) mod 65536 = x mod 65536.
Proof. intros x. change 4294967296 with (2 ^ 32). change 65536 with (2 ^ 16). apply mod_pow2_mod_pow2. lia. Qed.
Lemma mm32_8 : forall x, (x mod 4294967296) mod 256 = x mod 256.
Proof. intros x. change 4294967296 with (2 ^ 32). change 256 with (2 ^ 8). apply mod_pow2_mod_pow2. lia. Qed.
Lemma mm16_16 : forall x, (x mod 65536) mod 65536 = x mod 65536.
Proof. intros x. apply Z.mod_mod. lia. Qed.
Lemma mm8_8 : forall x, (x mod 256) mod 256 = x mod 256.
Proof. intros x. apply Z.mod_mod. lia. Qed.
Lemma addm16 : forall a b, (a mod 65536 + b) mod 65536 = (a + b) mod 65536.
Proof. intros. apply Zplus_mod_idemp_l. Qed.
Lemma addm8 : forall a b, (a mod 256 + b) mod 256 = (a + b) mod 256.
Proof. intros. apply Zplus_mod_idemp_l. Qed.
(* [comment removed for export] *)
Lemma sxaddm16 : forall a b, (szwrap 16 a + b) mod 65536 = (a + b) mod 65536.
Proof. intros a b. rewrite <- (Zplus_mod_idemp_l (szwrap 16 a)). change 65536 with (2 ^ 16). rewrite szwrap_eqm by lia. apply Zplus_mod_idemp_l. Qed.
Lemma sxaddm8 : forall a b, (szwrap 8 a + b) mod 256 = (a + b) mod 256.
Proof. intros a b. rewrite <- (Zplus_mod_idemp_l (szwrap 8 a)). change 256 with (2 ^ 8). rewrite szwrap_eqm by lia. apply Zplus_mod_idemp_l. Qed.


(* [comment removed for export] *)
Definition dsC : cfg :=
  CFG dfFB [] [EVar 1%nat; EVar 35%nat]
      [(addr! (AddrP.f_deflate_slow + 0x84)); (addr! (AddrP.f_deflate_slow + 0xa8)); (addr! (AddrP.f_deflate_slow + 0xb8)); (addr! (AddrP.f_deflate_slow + 0xc8)); (addr! (AddrP.f_deflate_slow + 0xec)); (addr! (AddrP.f_deflate_slow + 0xf4)); (addr! (AddrP.f_deflate_slow + 0x194)); (addr! (AddrP.f_deflate_slow + 0x1ac)); (addr! (AddrP.f_deflate_slow + 0x1d4)); (addr! (AddrP.f_deflate_slow + 0x1d8)); (addr! (AddrP.f_deflate_slow + 0x1e0)); (addr! (AddrP.f_deflate_slow + 0x2f8)); (addr! (AddrP.f_deflate_slow + 0x368)); (addr! (AddrP.f_deflate_slow + 0x370)); (addr! (AddrP.f_deflate_slow + 0x3f4)); (addr! (AddrP.f_deflate_slow + 0x424));
       (addr! (AddrP.f_deflate_slow + 0x410)); (addr! (AddrP.f_deflate_slow + 0x440)); (addr! (AddrP.f_deflate_slow + 0x480)); (addr! (AddrP.f_deflate_slow + 0x450)); (addr! (AddrP.f_deflate_slow + 0x47c)); (addr! (AddrP.f_deflate_slow + 0x504)); (addr! (AddrP.f_deflate_slow + 0x52c)); (addr! (AddrP.f_deflate_slow + 0x504)); (addr! (AddrP.f_deflate_slow + 0x530)); (addr! (AddrP.f_deflate_slow + 0x5b4)); (addr! (AddrP.f_deflate_slow + 0x5bc));
       (addr! (AddrP.f_deflate_slow + 0x640)); (addr! (AddrP.f_deflate_slow + 0x67c)); (addr! (AddrP.f_deflate_slow + 0x6b4)); (addr! (AddrP.f_deflate_slow + 0x698)); (addr! (AddrP.f_deflate_slow + 0x6c4)); (addr! (AddrP.f_deflate_slow + 0x738)); (addr! (AddrP.f_deflate_slow + 0x778)); (addr! (AddrP.f_deflate_slow + 0x74c)); (addr! (AddrP.f_deflate_slow + 0x778)); (addr! (AddrP.f_deflate_slow + 0x7fc)); (addr! (AddrP.f_deflate_slow + 0x808)); (addr! (AddrP.f_deflate_slow + 0x80c));
       AddrP.f_fill_window; AddrP.f_longest_match; AddrP.f__tr_flush_block; AddrP.f__tr_flush_bits; AddrP.f_memcpy] [].
End FXG.
