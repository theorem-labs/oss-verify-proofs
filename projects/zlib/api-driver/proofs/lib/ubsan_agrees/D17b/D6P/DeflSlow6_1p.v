(*                   (zlib 1.4): the P twin of flush's 1.4                 (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Callee6p TreesRod6p TreesApi6p DeflBlkApi6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflSlow6_1p () := KReplay.lz_vm "#$-5I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface3arrI!suf<DeflateState5cstrm00I!vP=Z!sD/!u^24list00!tet=d!s3%_state00C<!t/U4D17b3D6P!t$$Slow6_1p3FXG4Walk2RZC9!s|U2E17BitsLib2BR!xMW!tf$2DP5DPImg5psegs!zo>Z!zJI1!vAwFdC56Stdlib6ZArith6BinInt1Z3mulC!xes>ds_lit_bufsize!tK<2l!sB=3ad!u+=6of_natC!}n<length!{V25Logic3and00!yJZ6MemRel5cells!sjZ8DSLayout8p_windowK!u>;3nat!yN/!sE71!#4Jm7arr_len!sysget!vKc6p_prev!smfhead!sm[Z!sm&;zsl_scalars!tafstrm!tac9zsl_input!#4|[!#3I'BlkApi6p8zsl_outA!#4Du6RZmisc!t$v3CSTC8!s}U7CatExec6wbyte!xF[:SymEx2Expr2zw!uUv<region_facts!#6><p!#3^-!#:,51!#7==t!#8as9ds_w_size!t%t<ds_hash!t+%!}Cb=p_pending_buf!}Jc6zp_ou!vlu:cs_out_rev!t&t7ds!#4>$!wntcs_avail!v1$!vxb5zp_in!trt8cs!#6B$!#>y72eq!#K[-!#?;2!#CBv8apart_ijC4!}d&9micromega;ZifyClasses;rew_iff!y%$!tp2Peano2lt!siB5mkrelI!#?S?0!#3;24Znat5Nat2Z6inj_ltK!vX;1!sb>9is_nonneg!#4D;>pow_po!sN'!wg84True!ts5!sj+:pow!sf9!u^,:comparison!sp>7!sL%eK!#Mi@1I!w:5:ZM!wE,!s|$!yA$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#PW<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!#3S3!sF31!t@A=!t@0C!y7<4fin!#FqZ:FillWinMem5apar!#N3,5Lists7ListDef3n!#N/3!uE-prod!#Y=X!#Ep8:zr_!#A>$s!s{m<DSLOW_FRAME6K!uBA1!#PP`Acells_write_other!{+I3!#3'?2!~eF8!sJF5!}+E!t9G3!vb<!#_?&2!#6>A!t47!#6>:2!v`D5Psatz06!sOK!tLO1!w_@3!xLI!#5DE!waF3!sIE7!x+F6!#A:8or!#8-7!v_85!sOK7!#D>bA!#T?,_frame!sxc8zsl_SIZEC!u}78eq_ind_r!sD86!sD%!#]V<to_na!#M|u!#J6$p!#H-[!#dB&6BR!#Ht^!#Md&;d!#Xul:dsl_arrays!vVg9TreeM!s0$tree_len!tqd9dsl_pendA!#8k`9!s7$!wG^!sn&6mapped!uMc8d!{p?3not!#Lgu9!#[e$_s!t'w6in_GDo!#Y3<sub!wAa;sub_franges!#]yvGDoC!#v??;bv_unsigned!#8^D4!#A{l5rod6p!#5Q<moduloC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!#`$$!#hmqse!y{w8!}4%_i!#Hg59SatDivModCZ_mod!#QK%!#Rb&!#AK:3fs!#f\m3ZRF!t9=snd!#ds^D!#q9$_!x#1;!w+o;cells16_set!#?OJ4!{r>3Pol01!#dc?3!z9n;!#p{%!u5:!#E?:3!#ZeA7!#[P%!sMB9and_morph!#@n8!#\:$fl!smB6mkapp2!sLB3in!#]W68ZifyInst7Inj_Z_Z!#]8Dapp!sK+!#Q6$4List:rev_append!~$v:!#:&%eqo".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
  ltac2:(KReplay.run1z (kr_t_DeflSlow6_1p ()) [] "#'$+p%1p%2p%3p%4p%5p%6p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]S1=Q!s%$g003lg005ES1>g005cS1?Q1:O1g006Cg007dS1@f8f7f6f5f4f3O6g009:g00:<S1Ag00;DS1B!u#/;bS1C!s4$!s++!s%2!uV+CQ!uQ'DO1!s$1S1E!s95FQ!t9-!sq-CQ1EO1S1G!sW3H!sW7CQ!sO5Ig00<GS1Jp,3memp,1Sp,1pg00=]S1Kg00>:p,2dsO1!sy$!wQ$LO2S1Mf8f1O;g00?ZS1Np,1Sf4O2Q1Ng00@6S1Of5g00@SS1Pg00A3S1QQ1:f4O2O1O2Q1Op,1S!tv1!ty/2!vW1!vN&RO1S1S!u<1!uB'TO2S1UO2f3Q1@f<f;f:f9f8f7!x'$ASS1Vg00AnS1WQ1Af<g00C2S1Xp,1p!uU&3!xq$D;S1Yg00DZS1Z!s8$E9S1[Q1>f;O2g00FLS1\!s5&O7Q1VQ!sy,G_S1]!sy-!u2,^Q1Y!s%$Z!s6%_Q!sz%:O2Q!su%:!su5HfS1`!su'^Q!s[+9!s[+9!s[&g00ImS1a!s`'K9S1b!s`%p,2zp!wh$8O6!sQ%L@S1c!sQ$!sC$f8O4!s?%MJS1d!s<,3!s<%N]S1ef=f<f8O3g00P7S1f!w$'O4O2!s$,Q1@f>g00QNS1gf=g00RQS1hf8O1f7O3!w_'O6f0!u^&>Q!wK3!vE'!uc&=O2S1i!uf&!s3$j!vF/?Q!w8,!vA%iQ!sH4!vc7<!vc+<!w@+a!sV&!vY4;!vY$Q!vT%?!v>%;!vT$Q1d!s7,3!s7$ef@f?!s4%ff>!vW$;!vE3!tk'@!u54!tk$>!tk+>!y,1@!uC4!ue-a!sH&!u54<!u5/@!t|%<!u5+!s7+!u5'Af@!s4%ff?!u7%!u5/Q1@fBQ1gfAQ1hf<O1f;O3!ui$>f=!xH-B!uQ9@O2S1k!uT&!s3$l!uW/C!uW4kQ!sH+a!sH&!uW4?!uW/C!uF%?!uW+!s7+!uW'DfC!s4%ffB!ud$?!uW1!t['D!yQ9A!wd+A!yQ1D!ti6@!ti/D!tX%@!ti+!s7+!ti'EfD!s4%ffC!tk%!ti,Q1@fFQ1gfEQ1hf@O1f?O3!uC$BfA!w@-F!u,9C!u,+C!u,1G!u,6C!u,/G!tt%C!u,+!s7+!u,'HfG!s4%ffF!u:$C!u,/!t7'H!t76D!t7/H!s~%D!t7+!s7+!t7'IfH!s4%ffG!t9%!t7'Q1@fJQ1gfIQ1hfDO1fCO3!tg$FfE!v<%!tS$J!tS6F!tS/K!tB%G!tS+!s7+!tS'LfK!s4%ffJ!t`$G!tS,!sl'L!s[%H!sl+!s7+!sl'MfL!s4%ffK!sn%!sl%Q1@fNQ1gfMQ1hfHO1fGO3!tB$JfI!u?%!t0$N!sw%J!t0+O!s7%K!t0+PfO!s4%ffN!t=$K!t0'!sV$P!sV%L!sV+QfP!s4%ffO!sX%O4!t^%RQ1gfQQ1hfLO1fKO3!t&$NfM!t^%dfR!sr%N!sr+TfSfO!sr%R!t#$O!sr%!sC$UfTfP!sC%S!sE%O4Q1@fVQ1gfUQ1hfPO1fOO3!sm$RfQ!t5%efWfVfR!s_%V!sl$SO4g00SV!t#$VQ1N!#?<9RO1S1m!#>s0np,2spO2Q1N!s0$g00U6S1o!|D$B!#CI3!#=a%pO1S1q!s2%rO1S1sO2S1tO2O2S1u!tV+g00USS1vp,1SO2S1w!tj$UQ1tO2S1xO2S1y!sS%g00V1S1zQ1v!#;S'O2S1{!sX$O!#;g,KQ1^g00VMS1|!#Bx%O2S1}O2S1~!t$%20O2S21!v,-v!#7-'O2S22!s{'!#7B'}O2S23!sd&4O2S25!sd1`!sd,6!sd'`!ta2WhS27!ta+O2S28!sx&9O2S2:!sx/g00YFS2;!s}'!sz&!s7'Q1MO2S2<Q!vr&2=!t]1b!t],>!t]'!s:&!xj4pO1S2?!x`+2@O2S2A!th&BO2S2C!th2ZTS2!#7;$!t1%E!tl'!s;'!t>$PQ1QQ1>g00[[S2Fg00]7S2G!uw'!s`$HO1S2Ig00^PS2JQ!sD-S2KO2S2LO2!tX&!ug$N!tU/_nS2O!tU-PQ1z!tU$!s;'!#7z$g00a4S2Q!t+1RO2S2S!t++TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\!}U&uQ2\Q1@f[Q1gfZQ1hfUO1fTO3fYfXfWfV!}C%!sM%VQ1yQ2[Q1@f_Q1gf^Q1hfYO1fXO3f]f\f[fZ!sV%!sM%VQ21Q2ZQ1@fcQ1gfbQ1hf]O1f\O3faf`f_f^!sV$!sM&VQ25Q2YQ1@fgQ1gffQ1hfaO1f`O3fefdfcfb!sV%!sM%VQ2:Q2XQ1@fkQ1gfjQ1hfeO1fdO3fifhfgff!sV%!sM%VQ2=Q2WQ1@foQ1gfnQ1hfiO1fhO3fmflfkfj!sV%!sM%VQ2CQ2VQ1@fsQ1gfrQ1hfmO1flO3fqfpfofn!sV%!sM%VQ2NQ2UQ1@fwQ1gfvQ1hfqO1fpO3fuftfsfr!sV%NQ2UfQQ1ffxfwfvfu!#Hd&bNS2]Q1>!#=]%yO2Q1}!#6f$!s>/xO2Q!~u,!sE4wO2Q!}Y,!sE+=Q2QfvO1Q2R!sZ0!{K,Q2Ffv!~4$1S2^Q2J!s4%Q2!#9-&!}M$!s=+1NQ2IQ2^O!#Fn/@f|Q1gf{Q1hfvO1fuO3fzfyfxfw!ut%!tx-{O2S2_!uZ22_!uS?z!uS>y!uSCy!uS'`Q2J!s4%!uS5y!uS/`!uS1!tZ1|!wN;2_!tr<z!trCz!tr'aQ2J!s4%!tr5z!tr/a!wE0p+01AQ1gp+01@Q1hfzO1fyO3f~f}f|f{!wK4~O2S2b!u?:b!u?<}!u?C}!u?'cQ2J!s4%!u?5}!u?/c!w1<!uC$!xh>~!t[C~!t['dQ2J!s4%!t[5~!t[/d!vr2E!vr&DQ1hf~O1f}O3p+01Cp+01B!w<$!tt%!v~2!sE$!u1=!sE%!u4A!sJ&!u7%eQ2J!s7+!u:4!s@,!u=&e!vp3!tC'C!tCFC!tC'f!t%&C!tC<C!tC/f!vX0I!vX&HQ1h!sQ&!tu%!v^$Gp+01!t<$Ep+01D!v^+!tw'E!twFF!tw'g!t]&F!tw<F!tw/g!z+4!t%4G!t%'h!sg&G!t%<G!t%/h!ux-M!ux&L!ux&G!ux%F!ux%Kp+01!sg$Ip+01H!yX/!t]4I!t]%!t@&I!tZ<J!tZ-!si2!sA$!s&$2!s\3K!s\=K!s\'!uJ&Q!uJ&P!uJ&K!uJ%J!uJ%Op+01Np+01Mp+01L!#>W$!t8-M!t8=N!t8'g00bhS2i!#RK$!t>&S!t>&N!t>%MO3S2j!#\IAp+01RO2S2!#W4%!s6+!#W7-Q2j!#Wn7!uc$O2S2m!sc,!s6$nO7S2o!sf1`!sf9PO2!sc,PO2O7S2p!s`$a!s`'!#Q`2!vd$O6S2q!sN$c!sN%!sE%!sA$4S2r!sA$d!s>13S2s!s>$ep+01TQ2j!s>+tQ1f!ur$!u:$!tZ$!sr+uO2S2vO2S2wO2S2xO2S2yO2S2z!wO$cCS2{!vt,_g00d_S2|g00eJS2}!sA-O2Q1z!wO,^O2S2~g00ebS30g00fGS31!x]$}!xi$zg00ffS32!sj,!#e{'gHS33!{p$!s9%O2S34!vy$^Q!s?&^O2S35O<g00gbS36!yb$:!y2%2S37O1S38!z:&1PQ37!sl%9Q!sQ&!z5'P!s>%:O1S3;!sV-!s7$<O2S3=Q36Q2HO1S3>!{3'IO2S3?g00hGS3@!xf$sO2S3AQ!#OM%!tm$B!sv's!v;&vQ1tO2!#n{%3C!s/'D!sN'!s\$Eg00hoS3Fg00iKS3G!t,%f1O3pB0000i202HapB0120S3HQ3EQ3F!si'!t-+pB1!sF$If1Q33g00iog00jU!t7'O2Q3BeS3JO1S3KQ3Cg00k6S3Lg00kVS3MO1Q1?Q3M!wX$lBS3NQ1>!s3%`S3O!s3'm>S3Pg00mbS3Q!s;'nMS3Rg00nlS3SQ3Sg00oLS3Tg00olS3UQ1>g010WS3V!xU2Wg011:S3XQ!sA&!v2$YO4g011aS3ZO7g012AQ!t;&Q3TO2S3[g012cf0f2!uc$13US3\g0145S3]O2Q2]Q!s6%Uf0f!ur$]O3dg015A!t4$vf1O3O4S3^i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q2~f0i247__arith!s<$4i256__sat3!s6$5i26!s6%2!s6$6!s<'75cstr1!s5$7i28!s5$0!s5$8i294cstr!s4$9O4Q2|!|J$_!#n%&!s%2_O1S3!s'$`O1S3aO1S3bO1S3cO1S3dO1S3e!zF&!#XM'4O1O1S3fO2S3gQ30Q!}Y1Q32!}+'5Q3eQ3f!}5&!sX%hO<Q38Q39Q3;Q3=Q3>Q3?Q3AQ3DQ3HQ3IQ!yo$Q3LQ!ye/Q!y`&Q!y[&Q3P!x<,RQ!yG$Q3TQ!y=$Q3YQ!x{+!tE%iO4Q3ZO7Q3[Q3^!wn%!wb%!wY&3gf!vb%4!w-%!w:/!w1%!w$%!vx'!ys$5`S3jg016hS3kg017D!y/$>O2S3l!#4R&g017dg0199!#vL$2spp,1p!#7e%2dsO6S3mg01:P!sd%!||$vO4S3nO4S3oQ3kQ3lQ1_Q3mQ3nO4O2g01;0S3pQ!#Dy$T!#:tES!#9O-SO2p!#<j/EQ!#5e-NO2S3qO1S3r!#55,!s7$sO2S3t!#5h2Q!}?%uO1S3v!sY-u!s>%w!xUzWg01<@S3xQ3W!xOC1N!v:,!#3A&!xaCS3y!xd/S3zQ3rQ3tQ3vQ!uK=p-0!tl$!uQ1g01<gS3{Q1>f!v3$|!u['g01=ES3}!u`7g01=iS3~!u|9!v;@!#5a$vO2S40Q3Xg01>MS4!}b$13O2S42!vQ&g01?0S43!ss7f3O6S44!sK%TS45Q3S!w]C40Q3xQ!t,+S46O8!w];i2:4__x1pB012:i2;4__p!s4%;!vf&1V!#;N$f0O2f!#D9%1v!vb$47!#:V,:!s+$;f0Q20!{v+ffO3!xRA!xO/!xLC@!#5]&7O1S48O2S49Q!#=I'48!#=I+oQ1^!s7$S4:!#=T'4!$,Z&4<!#<o%!#=?$48!#=?+!#=9%4=!#=9/!sk,!#=9%4>Q3KQ4;f4Q3JO1S4?!z7,!s%$g01@6S4@Q3Mg01@VS4Ag01ABS4B!sD%AkS4C!sR$_O2S4DQ!s?$Q!s:&!$#|%2S4E!s9'ZO2S4FO3S4GO3S4Hg01BTS4IO2!{Q'O3S4J!{V-C@S4K!zJ$!{\$2O2S4Lf1Q!s;&!~I%f3!sE&!zR$MO4O4!~\,}!{^U!{H&!$&E%2S4Ng01C^S4Og01DES4P!tK$Y!sO'pO2O3S4Q!zl+RQ!{L+!tM:!}D9!|O:5O6S4S!u&@g01DhS4T!u5$2Q4QO3S4UQ3xg01EKS4!#:f$YQ11Q1r!w,%!#5E&O7Q!}JI!t'+!uu%WQ4NO3O3S4X!}c$!t1+8O3S4Y!v'+ZO8!}s=!}k'<4__x2!s4$<i2=4__x!sB%=!~#1!s%$2]Q1>f!#m<%f2O2O3Q1Vf4!{P$O!s?+!x|$[O2!#l`&4\!sG&2!sG$!#7h$f3O2O2!|+1!~m1<!s+$=!~y+1{!#]U+!#;b+]O2!#38+PfiO!#3$$4i2>!#Ba$!#32$>!#3J4i2?!sH%!#3f$?!sN-!#3`OK!}u0!|T,!|:&!|E$!|?&O4S4]!|1D!#9$U!#7^%N!#<8&!{7:4O6S4^!z7/!}\WN!#8r/!sr+46!z/E!z#%!yq%S4_!yt-VQ47f2O2Q1Nf2!#8p$`!#8}%2!y9B;S4af0Q1x!#SX&Vfj!#@h$!x^%!#96GS4b!xWB49Q4<Q4=Q!#7g&Q!#7`3!xl:4M!#5oE!#4H9S!~{H!#5f$C!#67'c!#?&&TO2S4dO3S4e!w|$!#4'6!xrW!#4B'NO3S4f!t&$e!y$3!siA!s[%!#4^&!yRP!#4K%S4g!wD01Vf3!#3q+!uq$h!#43%!#4Q&!yy%Of3!sF&i!sA+2!#4f$j!#4AKS4kf0Q1w!$@J$P!#HQ+XO2!#]M$Yfm!#I$$6!zF->!zL:!#4-;S4l!zXB!uw,!zF+@Q3MQ4A!#>X/3aO2S4m!s:1`O2S4n!s:'DQ4EO3S4oO3S4pO3S4qQ4IO2!sw4!sl2_O2S4rQ!#?J$sO3Q!#?B2tO3!|$3!#?E,4O2S4uf2!#5~-v!#?T+!sJ$5O2S4w!#?Y'6O2S4x!#?YEg01EnS4y!{K\!|j%RO2S4zQ!|Z%{!#GL1|!soBU!sV$z!}2L!#@WE!u/Fc!u2'!v}$}O3S4~!tW${!u/'50!t6az!su$c!su+1!#8[+!w6WX!su0!sSB~!wJ152!#3J$S53!#3QPi2@4__x4!s4$@i2A4__x5!s4$Ai2B4__x6!s4$!{V$!s%1g01FRS5!#A7&4!#3[$55f0O2S5!$0+%f0!#AN%5O2S57O2f4O2O2S58!#B/%!#AM$^f6!#B/$!sq%!sT%9Q1Of6!s}$O2S5:Q1Nf7!sA%;Q!tF/!#B6+5O2O2f6!#5-'6f!tA&S5<!#5/3!#5;B@!s+$A!s+$Bf0!#B_+!#5K3TO2O1S5=p+01U!#B}+Y!#B}-6fL!#Wa'PO:!#5k,!#5Y-!#ZL0@i2C2A!x+%CQ2iQ2oQ2zQ!#hu,3_!#^i&!s7+!#hk1B!$7V,5>O2S5?!#^;9!#hi0Q34Q3_Q5>!#^E%!sb%@!#^E~!#^E'W!#^E+!tE%A!{}+!#Xt95?!#^EP!vT&3_Q!#a_&5!#_Y%5B!v=9!v&%5@!#aR&!#aG~!#aG'5A!v$$!#a<C5B!#a<RQ3jQ!#`1'3!#`1,Q!#`+-!#s302kQ2lp!#_f/A!#J?F!#dCdxQ3Y!uzC1N!tu$^!#^]D!v&/S5C!#^Z\Q!#^K+!#FYR6Q44!#J^1!#7]E;S5D!#\M,N!#\M-!#\C6S5Ef0Q24!x8+fb!#\Fm!#J3G!#Ar/g01FlS5F!s1%G!xN$1^O2S5GQ4DO3Q4G!#Av45H!#At7!s+&Mf3!#Ap,5I!#B#-!#Q3-!#Z;`NQ4O!#?8&5O2S5J!#<j'K!#YnZS!#XIPYQ5JO3O3S5L!#L<;!svQ!#YA%5M!#KS/S5N!#KVV!#X{6f2O3Q!#XP,4[!#XDMS5Of0Q22!#XG6\O2!{9,Lfe!#K'`Q4bQ!#K-e!#J5&!{E$Q5GQ4nO3Q4oO3!{:'4tO3S5P!{5?xf4!z~-!{21!sI&w!{X1Q!{BE!#Eg9!#I1B!z#&!#I1L!{rE!#HCD!#Gna!{3&!#Gn'!#GA+R!{<V@!#G1$!#G%:Q!#FE+f6O3Q5:Q!#Eq057!#Ee%!#EUbS5S!#EX3!#EF3X!{|/6fH!#EF9!{n<O@i2D2A!#8o$DQ2iQ2pQ2y!#EF/`!#EF2`!#EF1LO2S5T!#E9L`Q1L!$-g&!sb$U!#E9~!#E96!tE%V!#BBCT!#E9X`!#E9'1L!#E9%W!#E99!v&$5U!#E9~!#E94V!#E9IW!#E9``!#E99!$8^02mQ2n!#E9+f|Q!#B~HQ5DQ!#@z$9!sy+f^!#@z~!#@z5!#@79!#s7&2Q5I!#?zzmO2S5X!#=X'Y!#?z~!#?z0X!#?&$Z!#?z:!#?4XQ!#>;$6!$J3+!#5=+[O2!xR,Hfa!#>;~!#>;;!#=\:uf2!#=a+6!xY,!xg$!#=B~Z!#=BR!y:,!#;ae5Sf0!wr,!#:=8W!w~/6fD!#:=9>i2E!#tJ$!x-%E!wz5O@i2F2A!sV%FQ2iQ2qQ2x!#:G/b!#:G2b!#Xg4DO1S5[O2S5\!#:OLbQ5[!#Xb&!sb$]!#Xb~!#Xb7!tE$^!#7XC\!#:OXb!#Xb+[!#:O%_!#:O9!v&$5]!#:O~!#:O4^!#:OI_!#:O`b!$9m/H>!#:Q+!$KO6P!#:S,x!$K{$!sT?O6e!#:uPB!so+fV!#:uO2>e!#:y_!#XAl4!#9RI!{K%2@O2O3S5`!#RKW!s]&!#v_+!#YSF!#YP'f1!#i4'2@O2S5a!#vH1!s=$!$4L2!$7/,>!wt,Y!wt0!#:=T1!$r4/g01IPO2S5b!tL$eQ4b!#[M$!z=$!s7$l!sY%!s7$Q3sO2S5c!sS&!#;'L!#R:+p!#uZ8nQ!#uA5O3S5d!#;^2v!#~C%S5e!#;BY!yMG}!#tL$5f!#p$/!y;H}!#;zK!tWGNQ4cO3S5gQ3xQ5f!tW'!t$`}!tv$N!sr3!#R~W`!sr1!sSAg!vl0!#SP$!#>hT!yp0!#R|$4if0!|]%5a!$4|%1NQ4jQ55!s1$f5f3O2!#SQ+3!}$$!%AO%Q59!sZ%!#SRLf0!#?z0!}T'6!#?k,7!}^-Ei2G!#?k$!s<%G!}P6!tk%5b!}1&!s3$c!$}&,O2eO>i2H2A!~B%HQ2iQ2rQ2w!#@7/d!#@72d!#@745O1S5hO2S5i!#@7LdQ5h!#@7&!sb$j!#@7~!#@77!tE$k!#=@Ci!#@7Xd!#@7+h!#@7%l!#@79!v&$5j!#@7~!#@74k!#@7Il!#@7`d!#@7/JYQ1=Q2RQ1=!$g</U!$g<%P!$0m$OO3S5m!%%z-!$SG6!#}b$n!%;1%!s3$oO7i2I1!$_:$Ig01K7!$nH+PO1!tF+!tC%!t/=5nQ5oO7!sn%ftQ2Rf:O6!sb,T!sb>2S!ta%Q2RO2S5pO7!#VR+U!s^A5pp!#C5'f0!$UU/OO2S5qO1S5!$UU,5qO1O2S5s!$UR2R!s>%tO1S5u!sV-t!s>%vQ!$SK0Q5rQ5sQ5uQ5v!#CuD!us-fR!#CvO!t5A!#WmC!{X3!$BQ[4^!#:sAfQ3X!#C_74Z!$A@N!$A=-f!#67$Of0f!wJ$w!#C=2!$+Y,2!$Gi4!#900;f0Q2PQ2S!wQ-UO4!wQ-!#CST!xrG4_Q!$Bq1Wfk!z/%5!tK-!xvxQ4gQ!$=0:Y!$=0&Zfn!}V$!#Yna!toA!#Ye2!#E,7!#YF}!$B@%!#YF553!#XzZ!uK44Q!$5>$5w!$5,$!#@{&!$3x$xQ1Of5!$4n%Q1Nf6f4!#AJ0!{5-!$5m%yf5!sm+5f6O2S5z!#AbR!#n6$!#Ah%!xp/U!xp'V!{|17!#6P'QO!xL%4i2J!#Au$9!s6$Ji2K7!s6$1!#;1$K!y#5O@i2L2Zi!s4$L!#9G+!#8d$c!#:h+T!#:h%O!t[%NO3S5{!$x,'PO4ei2M2A!s}%MQ2iQ2sQ2v!#BS/c!#BS2c!#BS4pO1S5|O2S5}!#BSLcQ5|!#BS&!sb$~!#BS~!#BS7|O2S60!#?\C}!#BSXc!#BS+|!#BS$61!#BS9!v&$5~!#BS~!#BS360!#BSH61!#BS`c!#o58!%FY,!#?a13<!wo$k!$-y$KSf0O1g01L3!|F%1Q1vO4i2N1ipB012Np!#\>+pQ!$kGH!#>}+M!tW,!#>}Q!#old!s%%!#V-2rQ4H!#V-3!$%?>!#jm&5!$%9,!s2/2!#pl15!$%U+!sM-!#k?%!sQ9!s6-M!sQ%!#qG`!$\6$!#qG$2Q1SO1O2S6!$H4'63!#V^h62O3Q4O!$My0qO2S64!s4'6O2O3S65!tI+6!#roZ!$^J87O6S67!#`^I65O3S68!#`V:!$eB$!#n>_;!z?6!$:{$4!%$^$1>Q1Of2f5O2Q5x!$eP$7!#;m%2Q59O2!#DX,5y!$3j6!$'/H;f0Q2E!%7$%ZO1Q2K!%6~5ZO!%9Y%!}[+<f@fUO9!}_-!#tw~!#tw-!}e9!$W@$bO2S69Q4q!$4/'!sM169!#a<8!~6D!$W,$7O2f8!~1-4!~=>8!s`08!s`1!~D04wf3!sc5x!~?I!#D\Y!{D&!#v|L!~jE!}i-!$TD$!#wH`i2O4__x!#Su$Oi2P4__x8!s4$PQ!y+;!#Ew'1Of0Q5z!$T,&!|k&8!|k/3!%vI$Of7f8O2S6:!$T=$5z!s:$!#FD,8!$5#$!#FD&5!#FD-6O2O2f7!t0%6:!$T>$!$5N=!$5TI!s+$O!s+$Pf0!}T&V!}T'!#aP0!}`1V!}`46f8f<!#=3'PO=!}j-Gi2Q!#Fu$!}J%Q!}\5O@Q1dQ!#F-/3ei2R2A!~C%RQ2iQ2tQ2ug01MNQ1AQ1FQ1HQ1IQ!&#D2Q!%D%$Sp+01Lp+01JO<Q1Vg01NTS6;!sb/!sN%!s^&!sV$O8!sQ%O`S6<!#@N%S!#Q$&L!%X~%1PkS6!v8$LO1!s8%RCS6>!sV-p!sV0SMS6?!tw,+01SO3!sA%TUS6@!t4+g01UZS6A!%G~$!s?&!%c>/3Q19g01VcS6B!y}$;!s{%f0O1Q45Q1:O1S6CO3O1S6DQ!sK++01Uf1O1Q!sB%!y<%i2S1x!xo$SO2!s$/!tL$!vI4T!vI/M!vI$Q!vD+T!vD'M!%mD$!v?%M!v?$Q!v:+T!se,!sL%!v51T!uo/!sx$Q!v'1T!v'4Q!u\2V!u\4!uW5!%Ez%VQ5!tD$QO3f0!uf6V!uf/O!uf2W!#zT+!uf-P!uf2W!se'P!uf8W!uR/W!uf6W!ufDY!ufH!u/-X!u/'Q!u//Q!u/2X!u/'Q!u/8X!ts/X!u/6X!u/DZ!u/D!wm&Z!#R@%Y!#R@%T!#R@$S!%OX$U!x'%!uT'Z!uT'S!uT/T!uT2[!uT'T!uT8[!u@/[!uT6[!uTD]!uTF!tl'U!tl2\!tl'U!tl8\!tX/\!tl6\!tlD^!tlB!w@&^!w@&]!w@&X!w@%W!w@%Y!w@%!u9$W!u92_!u9'X!u98_!t}/_!u96_!u9Da!u9D!t]-`!t]'Y!t]8`!tI/`!t]6`!t]Db!t]@!vn&b!vn&a!vn&\!vn%[!vn%]!vn%!u&'b!u&'[!u&8c!tn/c!u&6c!u&De!u&B!tB4d!t-/d!tB6d!tBDf!tB>!vD&f!vD&e!vD&`!vD%_!vD%a!vD%!tg1f!tS/g!tg6g!tgDi!tg@!sn'h!t&6h!t&Dj!t&<!ui&j!ui&i!ui&d!ui%c!ui%e!ui%!t;$j!tO6k!tODm!tO>!sl'l!slDn!sl:!u;&n!u;&m!u;&h!u;%g!u;%i!u;-n!t9C21!t9:g01W<!sG$p+020!ut$!v5%+01lp+01I!#tk/jO2S6EO1S6!%WF'PQ!s7%GO2S6H!#tn2m!#WE$IO1S6J!sY-I!s>%K!#n_L22p!%h5&m!#nbO6FQ6HQ6JQ!t<8!#nbT24!#hp%25p!%fp&o!#nea1!$jI%!w=$!$-3$zf0!$5w%l!#j>/k!%e'$S6LO2O2g01XY!xr$f1!wp0lO2S6MO1S6N!w=-M!sa%O!wm3o!s>%PO1S6Q!sV-!%_3$6R!wm;p-0!#Xd2!#_z5!%-8'F!$bD,!$7Q4G!$7Q66S!$Qe?!#_\24!#_L%f4!s?22!sO5u!#_uI!%=DV!#hv$?O2S6T!$4zM4NQ3X!#]k%6TQ64O3S6UO!$8Ig6!%-b$!%7j4!#a]VcQ3xQ6TO!$8;H!#`o96O6!$8m;~!tc[!w0+S6V!w3He!v},67!$96\!#aZ$i2T4__p!%H>$T!|,6!~E$f2!~B,4jO!#aI&xQ4h!s1$!#wC%6WQ54f7Q5!&>-$Nf4f3!s]%3Q5!%+t$8O!#vtT;!s+$Tf0!t#+!%+/+!%S+$f8Q1~!te$!sH,]!sH323!sH2`!sH48!sH1!#:D&!sH-<!sj2b!sH4A!#>p&1N!#Xo,!tv,!&7P/!#YN/25O!%ux'!s$/!ss%g01Z3S6Xp,2spQ1n!vk%!s{%!s<+!&9T$7!&80$!sb%!#8W,3O2O1S6Yp+024p,1Sf8!#zE$n!#6R$!#e@-!#rZB3i2U2Hx!yN$U!s+$Sg01ZPg01[Z!#7w$1p+01kQ6GO3e!#:tA!#<2$!#7=/J!$a,A!#5u3!sL%u!#d_-!#d1&!%FlE!#nFh2!#nF'5g!#4f3!sf@2Q3x!s[,!$D?c!#bj$3!#bj-1f4O2Q4jO3!~0$Q5x!$y%G@!#aR&23!#l$923!zv%fUfY!#?>/!#@xB19!#?+,g01]1S6ZQ18f0O2S6[!{D$Q6[Q!#>y$f7f1Q6NQ6OQ6QQ!#=z<!u~0!#<},!$M@D!#7k9!#7>I~!#;=h!%?,%!$g:'dO3S6\!#;Kg!yz$!$wl+!sr+~!sr\!#>dN!u;+!$L`g1VQ4`Q1zf1!#:00!$:0$!#jv'!$LL%VQ6WQ1zf4Q4iO!$LRQQ!#6/%Q!zZ%8O2p,1S!#67/7!{[O!{X$,1S!sv&1O2S6]!{R&]!&hH&6A!#7f$eO2!#6a-O;i2V3_H!%D<$Vi2W3_H!%DW$Wf1f0O2n20110!s#$12!s/&i2X1H!sK$Xi2Y2MS!s2$Y!sW=!sR'Z3_H!wU%Z!sSE[3_H!t{%[!sSE\3_H!%k`$\!sSE]3_H!s3%]!sSE^2_!ub%^!sR'1!sR6212Xfj!#8p$!s$'!&3$%!&-9&!&-+36ei2_3Hol!t,$_i2`3Hao!s3$`!tf+0!tf;a4Eout!s4$a!sTEb3Ein!s3$b!sSEc2Lh!s2$c!v=Ed2Lp!s2$d!sREe2Lw!s2$e!sR?2!sR$f3HIN!sS$fi2g4HOUT!s4$g!u5Eh5Hstrm!s5$h!tdEi3HPB!s3$i!sSEj3HHD!s3$j!sSEk3HPV!s3$k!sSEl2HW!s2$l!sREm2H!}&%m!sREn3Hs!wh%n!w<Eo2HC!sR$oi2p2HM!s2$p!w9Eq2Z!zw%q!sRC!s+$L!sxEr2Zs!s2$r!sREs2C!zn%s!sREt2C!v+%t!vYEu2C!zn%u!vXEv3Hb!#4/$vi2w3Hb!sl%wi2x2H!yu%xi2y2HR!s2$yi2z1!v'%zi2{2b!uc%{i2|1b!s1$|i2}2s!~?%}i2~2hd!s2$~i302pvpB0130i311!tq$31i321!{Z$32i332m!t[$33o").
Qed.

Lemma RZ_st_PB : forall m1 m w pv hd st (b : Z) bs X,
  RZ m1 m w pv hd st -> BRm m X ->
  PB <= b -> b + Z.of_nat (length bs) <= PB + PBL ->
  RZ m1 (wbytes m (zw b) bs) w pv hd st.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflSlow6_1p ()) [] "#'&[p%1p%2p%3p%4p%5p%6p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]S1=Q!s%$g003lg005ES1>g005cS1?Q1:O1g006Cg007dS1@f8f7f6f5f4f3O6g009:g00:<S1Ag00;DS1B!u#/;bS1C!s4$!s++!s%2!uV+CQ!uQ'DO1S1EO1!s$/S1F!s71O1S1GQ!t<-!st-CQ1FO1S1H!sW3I!sW7CQ!sO5Jg00<GS1Kp,3memp,1Sp,1pg00=]S1Lg00>:S1Mp,2dsO1!s|$!wW$NO2S1Of8f1O;g00?ZS1Pg00YFS1Qp,1pO1f4O2Q!s;$@6S1Rf5g00@SS1Sg00A3S1TQ1:f4O2O1O2Q1RQ!s^'Q1OO2S1UO2f3Q1@f<f;f:f9f8f7!wN$ASS1Vg00AnS1WQ1Af<g00C2S1X!sf'B!w#$g00D;S1Yg00DZS1Z!s8$E9S1[Q1>f;O2g00FLS1\!s5&O7Q1VQ!sy,G_S1]!sy-2!w}+^Q1Y!s%$Z!s6%_Q!sz%:O2Q!su%:!su5HfS1`!su'^Q!s[+9!s[+9!s[&g00ImS1a!s`'K9S1b!s`%p,2zpp,1Sf8O6!sQ%L@S1c!sQ$!sC$f8O4!s?%MJS1d!s<,3!s<%N]S1ef=f<f8O3g00P7S1f!w$'O4O2!s$,Q1@f>g00QNS1gf=g00RQS1hf8O1f7O3!w_'O6f0!u^&>Q!wK3!vE'!uc&=O2S1i!uf&!s3$j!vF/?Q!w8,!vA%iQ!sH4!vc7<!vc+<!w@+a!sV&!vY4;!vY$Q!vT%?!v>%;!vT$Q1d!s7,3!s7$ef@f?!s4%ff>!vW$;!vE3!tk'@!u54!tk$>!tk+>!y,1@!uC4!ue-a!sH&!u54<!u5/@!t|%<!u5+!s7+!u5'Af@!s4%ff?!u7%!u5/Q1@fBQ1gfAQ1hf<O1f;O3!ui$>f=!xH-B!uQ9@O2S1k!uT&!s3$l!uW/C!uW4kQ!sH+a!sH&!uW4?!uW/C!uF%?!uW+!s7+!uW'DfC!s4%ffB!ud$?!uW1!t['D!yQ9A!wd+A!yQ1D!ti6@!ti/D!tX%@!ti+!s7+!ti'EfD!s4%ffC!tk%!ti,Q1@fFQ1gfEQ1hf@O1f?O3!uC$BfA!w@-F!u,9C!u,+C!u,1G!u,6C!u,/G!tt%C!u,+!s7+!u,'HfG!s4%ffF!u:$C!u,/!t7'H!t76D!t7/H!s~%D!t7+!s7+!t7'IfH!s4%ffG!t9%!t7'Q1@fJQ1gfIQ1hfDO1fCO3!tg$FfE!v<%!tS$J!tS6F!tS/K!tB%G!tS+!s7+!tS'LfK!s4%ffJ!t`$G!tS,!sl'L!s[%H!sl+!s7+!sl'MfL!s4%ffK!sn%!sl%Q1@fNQ1gfMQ1hfHO1fGO3!tB$JfI!u?%!t0$N!sw%J!t0+O!s7%K!t0+PfO!s4%ffN!t=$K!t0'!sV$P!sV%L!sV+QfP!s4%ffO!sX%O4!t^%RQ1gfQQ1hfLO1fKO3!t&$NfM!t^%dfR!sr%N!sr+TfSfO!sr%R!t#$O!sr%!sC$UfTfP!sC%S!sE%O4Q1@fVQ1gfUQ1hfPO1fOO3!sm$RfQ!t5%efWfVfR!s_%V!sl$SO4g00SV!t#$VQ1P!#@T0!#@W-!#<|+mO1S1n!#@d0op,2spO2Q1P!s0$g00U6S1p!|Q$B!#By3!sp&qO1S1r!s2%sO1S1tO2S1uO2O2S1v!tc+g00USS1wp,1S!t1$Q1Rp,1S!t{@!t7%!tz$x!#Bb0!s$&2S1yQ!t;'z!t;%g00V1S1{Q1w!#<H'O2S1|!tC%!#<\,LQ1^g00VMS1}!#C2%O2S1~O2S20!s}$S21O2S22!vz-w!#7{'O2S23!s{'!#87'!sd$4!sd&5O2S26!sd1`!sd,7!sd'`!ta2WhS28!ta+O2S29!sx&:O2S2;!sx1Q!sx,<!s:$U!sS&=O2S2>!sS1b!sS,?!tM'!s:&!wR4qO1S2@!y8+2AO2S2B!t'&CO2S2D!t'/g00ZTS2E!{o$!t1%F!t1&!s;+!t>$SQ1TQ1>g00[[S2Gg00]7S2H!ug'!s`$IO1S2Jg00^PS2KQ!sD-S2LO2S2MO2!tX&NO2S2O!tU/_nS2P!tU-QQ1{!tU$!s;'!#8_$g00a4S2R!t+1SO2S2T!t++UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]!~:&vQ2]Q1@f[Q1gfZQ1hfUO1fTO3fYfXfWfV!~$%!sM%VQ1zQ2\Q1@f_Q1gf^Q1hfYO1fXO3f]f\f[fZ!sV%!sM%VQ22Q2[Q1@fcQ1gfbQ1hf]O1f\O3faf`f_f^!sV$!sM&VQ26Q2ZQ1@fgQ1gffQ1hfaO1f`O3fefdfcfb!sV%!sM%VQ2;Q2YQ1@fkQ1gfjQ1hfeO1fdO3fifhfgff!sV%!sM%VQ2>Q2XQ1@foQ1gfnQ1hfiO1fhO3fmflfkfj!sV%!sM%VQ2DQ2WQ1@fsQ1gfrQ1hfmO1flO3fqfpfofn!sV%!sM%VQ2OQ2VQ1@fwQ1gfvQ1hfqO1fpO3fuftfsfr!sV%OQ2VfQQ1ffxfwfvfu!#II&bNS2^Q1>!#>B%yO2Q1~!#7K$!s>/xO2Q!~e,!sE4wO2Q!}I,!sE+=Q2RfvO1Q2S!sZ0!{K,Q2Gfv!}|$1S2_Q2K!s4%Q2M!#8w%!}M$!s=+1PQ2JQ2_O!#GS/@f|Q1gf{Q1hfvO1fuO3fzfyfxfw!ut%!tx-{O2S2`!uZ22`!uS?z!uS>y!uSCy!uS'aQ2K!s4%!uS5y!uS/a!uS1!tZ1|!wN;2`!tr<z!trCz!tr'bQ2K!s4%!tr5z!tr/b!wE0p+01AQ1gp+01@Q1hfzO1fyO3f~f}f|f{!wK4~O2S2c!u?:c!u?<}!u?C}!u?'dQ2K!s4%!u?5}!u?/d!w1<!uC$!xh>~!t[C~!t['eQ2K!s4%!t[5~!t[/e!vr2E!vr&DQ1hf~O1f}O3p+01Cp+01B!w<$!tt%!v~2!sE$!u1=!sE%!u4A!sJ&!u7%fQ2K!s7+!u:4!s@,!u=&f!vp3!tC'C!tCFC!tC'g!t%&C!tC<C!tC/g!vX0I!vX&HQ1h!sQ&!tu%!v^$!t7$Fp+01Ep+01D!v^+!tw'E!twFF!tw'h!t]&F!tw<F!tw/h!z+4!t%4G!t%'i!sg&G!t%<G!t%/i!ux-M!ux&L!ux&G!ux%F!ux%!sb$Jp+01Ip+01H!yX/!t]4I!t]%!t@&I!tZ<J!tZ-!si2!sA$!s&$2!s\3K!s\=K!s\'!uJ&Q!uJ&P!uJ&K!uJ%J!uJ%Op+01Np+01Mp+01L!#>W$!t8-M!t8=N!t8'g00bhS2j!#S0$!t>&S!t>&N!t>%MO3S2k!#]-Ap+01RO2S2l!#SZ$!s6+m!#Wt,Q2k!#XS7!uc$O2S2n!sc,!s6$oO7S2p!sf1`!sf9PO2!sc,PO2O7S2q!s`$a!s`'!#RE2!vd$O6S2r!sN$c!sN%!sE%!sA$4S2s!sA$d!s>13S2t!s>$ep+01TQ2k!s>+uQ1f!ur$!u:$!tZ$!sr+vO2S2wO2S2xO2S2yO2S2zO2S2{!wO$cCS2|!uJ$Y!s%'_O1S2}O1S2~O1S30g00d_S31g00eJS32Q1_Q30O2Q1{!#NV&mO1S33O2S34g00ebS35g00fGS36Q1>Q32!xz${g00ffS37!t>$^g00gHS38!{w$^O2Q30Q33Q!s7%!st%9O<g00gbS3:!ya$:!y1%2S3;O1S3!#K1$wQ1SQ3;O1O2S3=Q!sQ&!z4'P!s>%>O1S3?!sV-!s7$@O2S3AQ3:Q2IO1S3B!{2'JO2S3Cg00hGS3D!u]$tO2S3EQ!#O<%^O2S3F!sv't!v+&wQ1uO2!#o&%3G!s/'H!sN'!s\$Ig00hoS3Jg00iKS3K!t,%f1O3pB0000i202HapB0120S3LQ3IQ3J!si'!t-+pB1!sF$Mf1Q38g00iog00jU!t7'O2Q3FeS3NO1S3OQ3Gg00k6S3Pg00kVS3QO1Q1?Q3QO1g00lBS3RQ1>!s3%`S3S!s3'm>S3Tg00mbS3U!s;'nMS3Vg00nlS3WQ3Wg00oLS3Xg00olS3YQ1>g010WS3Z!xM'S3[g011:S3\Q!s<%!xR%]O4g011aS3^O7g012AQ!t6&Q3XO2S3_g012cf0f2!u^$13US3`g0145S3aO2Q2^Q!s6%Uf0f!um$aO3dg015A!tJ$wf1O3O4S3bi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q34f0i247__arith!s<$4i256__sat3!s6$5i26!s6%2!s6$6!s<'75cstr1!s5$7i28!s5$0!s5$8i294cstr!s4$9O4Q31Q3!{g$!}=,YQ30O1S3cO1S3dO1S3eO1S3f!z%%33!#X_&4O1S3gO1S3hO2S3iQ35Q!},1Q37!|j'9Q3fQ3h!|s'!sX$jO<Q3<Q3=Q3?Q3AQ3BQ3CQ3EQ3HQ3LQ3MQ!yU$Q3PQ!yK/Q!yF&Q!yA&Q3T!x#,VQ!y,$Q3XQ!x{$Q3]Q!xf,!tE$kO4Q3^O7Q3_Q3b!wY%!wM%!wD'if!vM%4!vq%!v}/!vt%!vk%!vc'S3l!ya$5`S3mg016hS3ng017D!xu$>O2S3oQ1_g017dg0199!#v4$2spp,1p!#7H%2dsO6S3pg01:P!s_%!|`$wO4S3qO4Q3nQ3o!vn$pQ3qO4S3rO2g01;0S3sQ!#D\$T!#:WES!#92-SO2p!#<M/EQ!#5I-NO2S3tO1S3u!#4q,!s7$vO2S3w!#5L2Q!#5L$xO1S3y!sY-x!s>%z!xSz!~K%!uh%O2S3{g01<@S3|Q3{!x]C1P!vJ,!sh'!xoCS3}!xr/S3~Q3uQ3wQ3yQ!u[=p-0!t|$!ua1g01<gS40Q1>f1O2S4!uk+g01=ES42!up7g01=iS43!v49!vKFwO2S44Q3\g01>MS45!s<$3O2S46!vQ&g01?0S47!ss7f3O6S48!sK%TS49Q3W!wmC44Q3|Q!t,+S4:O8!w];i2:4__x1pB012:i2;4__p!s4%;!vf&1V!#;B$f0O2f!#D+%1w!vb%;!#:J,:!s+$;f0Q21!|-+ffO3!xRA!xO/!xLCD!#?w&7O1S4<O2S4=Q!#=='4<!#==+pQ1^!s7$S4>!#=H'4?!s/'@!#<c%!#=3$4<!#=3+!#=,%4A!#=,/!sk,!#=,%4BQ3OQ4?f4Q3NO1S4C!z7,!s%$g01@6S4DQ3Qg01@VS4Eg01ABS4F!sD%AkS4G!sR$_O2S4HQ!s?$Q!s:&!$$T%2S4I!s9'ZO2S4JO3S4KO3S4Lg01BTS4MO2!{Q'O3S4N!{V-C@S4O!s{$!{\$2O2S4Pf1Q!s;&!sA-!zN$Qf3!~n'O4S4R!s5/O4!#3%'!|79!zQB!{]%!#m4%2S4Sg01C^S4Tg01DES4U!|A$[!sO&3gO2S4VO3S4W!{++XQ!{d'!tP:!}\:!|g:5O6S4Y!u,@g01DhS4!~#$46Q4WO3S4[Q3|g01EKS4\!u'&11Q1s!wE%]!t}&O7Q!}bI!t'+!ux%{Q4SO3O3S4^!}{$!t1+8O3S4_!v'+`O8!~3=!~''<4__x2!s4$<i2=4__x!sB%=!~?1!s%$2^Q1>f!#m7%f2O2O3Q1Vf4!{h$R!s?+!y@$aO2!#oz&4b!sG&2!sG$!#8$$f3O2O2!|D1!#3,0<!s+$=!#39'1|!#]`+!#<2+]O2!#3P+PfiO!#3@$4i2>!#Br$!#3J$>!#3b4i2?!sH%!#3~$?!sN-!#3xOO!~50!|l,!|L'Pf1!|B/c!|4C!#9@V!#7v%S!#<P&!{7:4O6S4d!z7-!}_XS!#92/!sr,:!z/E!z#%!yq%S4e!yt-VQ4;f2O2Q1Pf!#9:-2!y6B;S4ff0Q2=!#t0'p+01VfZ!#A:$!x`%!#9PGS4g!xYB4=Q4@Q4AQ!#8%&Q!#7z3!xq9!#6E,4O2S4hf2!y%/if1Q4Q!#6>D!#4lP6O6!#3_G!#6v$C!#6v'j!#3o%!s?&!u#$k!#@:&NO2S4l!#4,$m!xv$!#4}5!ylX!#5<'SO3S4n!t&$m!yz3!siA!s[%!#5X&!zLP=i2@4__x4!s4$@!z`'o!xJ3!#5E,2Q1Lf3!v1&pO2S4q!#5H%!#5f&!{6%Rf3Q1Lf4!sP$O2S4r!sH+2!#6&$s!#5]J@!{Y'tf0Q2<Q!$B|,!$Ay'S!#JR+XO2!{u%Yf]!#K%$7!{u->!{{:!#5_;S4u!|/B!vH0!{u+DQ3QQ4E!#@L/30O2S4v!s:02}O2S4wQ!#@P$xO3Q4MO2S4y!si4!s^2~O2S4z!s:'HQ4IO3S4{O3S4|O3S4}Q!#A90O3!}W9hf2!}\&6O2S4~O4S50!#AC77O2S51f5!}|,!#A@Og01EnS5!|5W[!{J$!}Q%mO2S53!#Ml'!|mE53!~:1DO2Q!~+&5!#J0155!~/E!#BND!~QGjQ4kO3S56Q3|Q54!tO+!#3V`53!uF$j!su+8!su+!w>X^!su0!tJB6!vj29!#4<$S5!#;iP!#Bb$@i2A4__x5!s4$Ai2B4__x6!s4$Bi2C4__x7!s4$CQ!}77g01FRS5;!#3z%0!#C+%6O2O2!$Nh%Q1Rf4Q1Lf5!#4}$5<O2S5=f0O2S5>O2S5?!#D'%!#CI$^f7!#D'$!s`%f5O2S5@Q1Rf6Q1Lf7!#5A%O2S5AQ1Pf7!sH%BQ!tT+4!#D9-5!tY$6!tY+6!|n%Cf4O2S5D!#5q3!#5}HA!s+$B!s+$Cf0!#Dk-!#65@TO2O1S5Ep+01U!#E@+Y!#E@-6fL!#ZL'PO;!#6U,!#6C-!#]50@i2D2A!x[%DQ2jQ2pQ2{Q2|Q2}Q30!#a8%!s2$!#Q\%B!$:B,5F!#d\$5G!#`m82}Q5F!#`d%5F!#jj+9!#`j~!#`j'Z!tE,\Q3!#>R&!#[0;5G!#`gPQ3lO4Q3m!#_a%2}!#_a&Q3rO2Q!#_\-!#rF02lQ2mp!#_>/A!#IGF!v,b[Q3|Q3[!u}C1P!tu$^!#]}D!v,/S5H!#]z\Q!#]k+!#E=R:Q48!#If1!#4yE;S5I!#[m,P!#[m-!#[c6S5Jf0Q25!x8+fb!#[fm!#I9F!#?T0g01FlS5K!s1%GU!sK$^O2S5LQ4HO3Q4K!#@8%!#YZ,5M!#?H7!y[&f2Q4RO4!#O~-!#Y1`SQ4T!#=j&nO2S5N!#9q'O!#XaZY!#W<P[Q5N!#?/$P!#J5:!svR!#X4%5Q!#IL/S5R!#<2U!#Wn7f2O3Q!#WC,4a!#W7MS5Sf0Q23!#W:6\O2!z|,Lfe!#W:&!s+$!#HESQ4gQ!#HH_!#Gf<!{<$Q5LQ4zO3Q4{O3!{14O3S5T!#GU=!s1$51f6!#F}-!#GZ+0Q1>!#>;$U!#aq/5V!{ZE!#C-V!z<%!#G;+!#FEF!|2E!#EbD!#E5a!{K&!#E5'!#D`+W!#D`V!#DX$!#DP$!#DH=Q!#C]+f7O3Q5AQ!#C&4^!#B},!#BjhS5X!#BmB!#B[3X!|a/6fH!#B[9!|S<O@i2E2A!#9?$EQ2jQ2qQ2zQ2|Q2~!#B[,~!#B[+N!#BN%Y!#BN9~!sI$!$-:$N!#BN~!#BN54l!#BFIY!#BF`~!#BF<!$4~02nQ2o!#BF+f|Q!#@3HQ5IQ!#>/$:!sy+f^!#>/~!#>/5!#=D9!#=J03Q4QO4!#`G-!#=VxEO2S5Z!#;4'[!#=V~!#=V0Z!#8<$\!#=V:!#<hXQ!#;o$7!$Fe+!~4,[O2!xd,Hfa!#;o~!#;o>!#;$:!xo04Q51!xo$4~!xj$!#:a{\!#:aU!y=,!#9$k5Xf0!w{/!#7LEW!x>/6fD!#7L9>i2F!#q1$!xF%F!x:5O@i2G2A!sV%GQ2jQ2rQ2yQ2|Q30Q3c!$5E+3cO!$4}-DO1S5]O2S5^!$4uBcQ5]!#S7&!sX$_!$4u~!$4u6!tE%`!#7lC^!#7lR!v;%cQ!$8:&5]!$61$5a!v3:!v&$5_!$8&&!$7w~!$7w'5`!v$$!$7lC5a!uuQ!#:`%r!$6f&c!#:c&O2g01H>!#:b+!$H$6P!#:d,x!$HT$!sT?O6e!#;-P!${>+fV!#;-O2?e!#;2_!#U_l8!#9QI!{K%2AO2O3S5b!#O~W!s]&!#r3+!#VqF!#Vn'f1!#c|'2AO2S5c!#qY1!s=$!$122!$3m,!%+t+fY!wt0!#:<T1!$ne/g01IPO2S5d!tL$eQ4g!#Xk$!z=$!s7$!$=?$R!s7$Q3vO2S5e!sS&!#;&O!#Od+|!#OC$!#Ou2zQ!#p|'!#O_0f!#;]2i!#;>%S5g!#;Av!yP&k!#?{%53!#n\'h!#jp/!yIHk!z$5!#nd]SQ4jO3S5iQ3|Q5h!tW'!t$`k!tv$!$';&S5j!#PR`b!su0!sSBi!vo0!#P|$!#>uZ!z/3!#PP$4rf0!|w%5c!$1d%1PQ4sQ5=!s1$f5f3O2!#P}+3!}B$!#nP&5@!sZ%!#PwRf0!#@8?!~''6!#@%,8!~5-Fi2H!#@%$!}s%H!~#6!u$%5d!}`&!s3$e!$z2,O2eO>i2I2A!~q%IQ2jQ2sQ2x!#@M&e!#@M,e!#@M/5O1S5kO2S5l!#@MBeQ5k!#@M&!sX$m!#@M~!#@M7!tE$n!#=VCl!#@MXe!#@M+k!#@M%o!v3:!v&$5m!#@M~!#@M4n!#@MIo!#@M`e!#@M/JYQ1=Q2SQ1=!$d'/U!$d'%P!$'x$OO3S5p!$~i-!%B470O2S5q!%8]%!s3$rO7i2J1!$\&$Jg01K7!$k7+PO1!tF+!tC%!t/=5qQ5rO!#z7$JftQ2Sf:O6!sb,T!sb>2T!ta%Q2SO2S5sO7!#Vy+U!s^A5sp!#CK'f0!$Ra/OO2S5tO1S5!$Ra,5tO1O2S5v!$R^2R!s>%wO1S5x!sV-w!s>%yQ!$PG0Q5uQ5vQ5xQ5y!#D3D!u;-fR!#D4O!t5A!#X<C!#D33!$?5Z4d!#:{A!|+$!$8+7`!$=|N!$=y-f!#`#$Rf0f!wJ$z!#CS2!$#:,2!$DM4!#9+0;f0Q2QQ2!zF-fUO4!wQ-!#CiT!xrG4eQ!$?X6Wf[!z4%5!tP-!x{xQ4oQ!$8OIY!$8O&Zf^!}j$!$8O`!t~B1!#Z64!#EW250!#Yo`55!ztE!#Yr,!#^;-:!#YK`!uT7;Q5>Q1PQ5zf4!{--3!$-v$!{P$5Q1Lf6!$/v'Q1Pf6f4!#Am0!{\-!sm$S5|f5!st+5f6O2S5}!#B,X!s+$B!#B38!y@/U!y@'V!|`17!#74'QO9!yR%i2K!#B@$!s6%Ki2L7!s6$1!#;m$L!yO5O@i2M2Zi!s4$M!#:'+!#9H$c!#;L+T!#;L%O!t[%NO3S5~!$uX'PO4ei2N2A!s}%NQ2jQ2tQ2w!#Bv&d!#Bv,d!#Bv/qO1S60O2S61!#BvBdQ60!#Bv%!sX%2!#Bv~!#Bv6!tE%3!#@#B61!#BvXd!#Bv'60!#Bv$64!v3:!v&$62!#Bv~!#Bv363!#BvH64!#Bv`d!#Bv+!#p#-!%Ck,!#@+13@!v>$n!$+x$KSf0O1g01L3!|,%1Q1wO4i2O1ipB012Op!#\w+pQ!$hfH!#?H+N!tW,!#?HQ!$Qzg1!$I-4wQ4L!#Vd3!#k>=!$#L'!$GL-!s2/2!#kg15!#8s&U!sM/!$#v/!sQ3!s6-Q!sQ%!#r#`!$G'$!$bh'!$p:$65!#U8&66!#W1h65O3Q4T!$T00rO2S67!s4'6O2O3S68!tI+9!#sOZ!$Ut87O6S6:!#a?I68O3S6;!#a7:!$bI$!#<N_;!z?6!$8z$4!$}v$1>Q1Rf2f5O2Q5{!$bW$!%Q0%f2Q5@O2!#D{,5|!$1~6!#;sH;f0Q2F!%4:%ZO1Q2L!%485Z!%48$!}[-<f@fU!#;j&!s+$!#uW~!#uW11!}h8!$Sp$cO2S6<Q4}!}s'!sM26<!#au8!~9E0Q1>f8O2f9!~4-4!~@>6!s`09!s`1!~G05Uf3!sc29Q51!~BI!#DkY!{G%!#Dk6!t6:!~mE!}l-!$Ob$!#x$fi2P4__x8!s4$Pi2Q4__x9!s4$QQ!y5>!#F-'1Rf0Q5C!#`;$!#E?%wf9!|w/3!%u%$Rf8f9!$OQ&5}Q1Rf7Q1Lf8!#FP/8!$2{$!#FP&5!#FP-!$Pu$7!#FM'7!yG$5!#FJ;!$3VU!s+$P!s+$Qf0!}p&V!}p,!#b,=!~31V!~346f8f<!#=^'PO>!~=-Hi2R!#G/$!}u%R!~/5O@Q1dQ!#F@/3ei2S2A!~n%SQ2jQ2uQ2vg01MNQ1AQ1GQ1IQ1JQ!%}-2Q!tR%Sp+01Lp+01JO<Q1Vg01NTS6=!sb/!sN%!s^&!sV$O8!sQ%O`S6!#v>&S!#uZ&L!%Vc%1PkS6?!s8%1!s8%RCS6@!sV-p!sV0SMS6A!tw,+01!%H[$g01TUS6B!t4+g01UZS6!%m~%!s?&!%~5/3Q19g01VcS6D!zD$;!s{%f0O1Q49Q1:O1S6EO3O1S6FQ!sK++01Uf1O1Q!sB%!yQ%i2T1x!x~$TO2!s$/!tL$!vI4T!vI/M!vI$Q!vD+T!vD'M!%kf$!v?%M!v?$Q!v:+T!se,!sL%!v51T!uo/!sx$Q!v'1T!v'4Q!u\2V!u\4!uW5!%C_%VQ5!tZ$QO3f0!uf6V!uf/O!uf2W!#{`+!uf-P!uf2W!se'P!uf8W!uR/W!uf6W!ufDY!ufH!u/-X!u/'Q!u//Q!u/2X!u/'Q!u/8X!ts/X!u/6X!u/DZ!u/D!wm&Z!#RR%Y!#RR%T!#RR$S!%M=$U!x'%!uT'Z!uT'S!uT/T!uT2[!uT'T!uT8[!u@/[!uT6[!uTD]!uTF!tl'U!tl2\!tl'U!tl8\!tX/\!tl6\!tlD^!tlB!w@&^!w@&]!w@&X!#`Q%!w@%Y!w@%!u9$W!u92_!u9'X!u98_!t}/_!u96_!u9Da!u9D!t]-`!t]'Y!t]8`!tI/`!t]6`!t]Db!t]@!vn&b!vn&a!vn&\!vn%[!vn%]!vn%!u&'b!u&'[!u&8c!tn/c!u&6c!u&De!u&B!tB4d!t-/d!tB6d!tBDf!tB>!vD&f!vD&e!vD&`!vD%_!vD%a!vD%!tg1f!tS/g!tg6g!tgDi!tg@!sn'h!t&6h!t&Dj!t&<!ui&j!ui&i!ui&d!ui%c!ui%e!ui%!t;$j!tO6k!tODm!tO>!sl'l!slDn!sl:!u;&n!u;&m!u;&h!u;%g!u;%i!u;-n!t9C21!t9:g01W<!sG$p+020!ut$!v5%+01lp+01I!#ua/jO2S6GO1S6!%Uo'SQ!s7%IO2S6J!#ud2m!#Wp$KO1S6L!sY-K!s>%M!#oUQ22fv!s}%!#oUN6HQ6JQ6LQ!t>8!#oUc24!#i;%25fyp+01o!#oUa1!$i%%!wK$!$/3${f0!$79%l!#j^/k!%bv$S6NO2O2g01XY!y$$f1!w~0lO2S6OO1S6P!wK-O!sa%Q!w{3o!s>%RO1S6S!sV-!#zy$6T!w{;p-0!s%2Q!#V$Aw!%%s,J!$a<+!$8w5K!$8w66U!#V'7!#Th&!s<+Qf5Q4hO4O4!#`P'!s+&P!#a\1!#`m25U!#UQH!%;CW5!w9$@O2S6V!$6BM4SQ3\!#^c%6VQ67O3S6WO!$9lg6W!tW$!#_g$V!$;V&N!$;V&6XO!$9wf!ud$6V!sr3!#Y696:!s@;!#bB98O6!sXR9!sXT:!sXT;!sX>3!vc[!yIP!x++O!%BH;<O6O7!s$-!#e6ci2U4__p!%Hy$Ui2V4__p!s`%Vi2W4__p!%:Z$Wi2X4__p!%,E$Xi2Y4__p!%,E$Y!#3`D1VQ1Pf3!#6++5{O!#el&@Q4q!s1$f3!#fF$;f8Q5;f9Q5;f:Q5;f;Q5;f<Q5!&8&$Pf4f3!sn%3Q5=O2O2f=O!#Og,!#<1'!s+/!#f_C!s+$U!s+$V!s+$W!s+$X!s+$Yf0!tM+!$>m+8!tT%8Q2B!#Ao&1P!#[n,!sF+!&840!#\M/25O!%v\'!sk-!$X~'!t2,9!sE/]!sE44!sE/X!sE40!sE,p!&UF$!tj'y!s@,g01Z3S6Yp,2spQ1oO2!sN,!s<+!&;O$7!&:'$!sb%!#<\,3O2O1S6Zp+024!#=15f8!#~|$n!#:i$!#^y-!#wRB3i2Z2Hx!z2$Z!s+$Tg01ZPg01[Z!#<6$1p+01kQ6IO3e!#??A!#@W$!#;E/N!#:N?!#i,24!sL'h!#iT-!#h~&!%HGE!#s>h6!#s>'5i!#7Y2!sfA!%;a$!s['!#3QV!~B1PQ1w!}P$2!#gV&!&`B$4sO3Q1Pf2!~T$!}NG!#f-&23!#px923!|D%fUfY!$gE/!#ECB19!#CC,g01]1S6[Q18f0O2S6\!{S$Q6\Q!#C8$f3f1Q6PQ6QQ6SQ!#B9<!u~1>Q!#A0,!$RqD!#9U95j!#?NL4kQ53O3S6!%MMi6]!#?N,!$l{&4j!#?N'^!#?Ng6!$T?/!sr,3!sr\!#<]O!u;'!$RDp!#;0&1!#66$1!#;001Rf1Q4p!s8&!#zW%!sY'4!sY%4!$7f$5<!#:lXf0Q!#6|4!{J%8O2!#7-+!#7+-8!|PMO2!#6~-O;i2[3_H!#>U$[i2\2MP!s2$\f1f0O2n20110!s#$12!s/&i2]1H!sK$]i2^3_H!#?I$^!sX=!sS'_3_H!wV%_!sSE`3_H!t{%`!sSEa3_H!%n<$a!sSEb3_H!s3%b!sSEc2_!uc%c!sR'1!sR6212]fj!#95$!s$'!&5O%!&0`&!&0S36ei2d3Hol!t,$di2e3Hao!s3$e!tf+0!tf;f4Eout!s4$f!sTEg3Ein!s3$g!sSEh2Lh!s2$h!v=Ei2Lp!s2$i!sREj2Lw!s2$j!sR?2!sR$k3HIN!sS$ki2l4HOUT!s4$l!u5Em5Hstrm!s5$m!tdEn3HP!#|r$n!sSEo3HHD!s3$o!sSEp3HPV!s3$p!sSEq2HW!s2$q!sREr2HS!s2$r!sREs3Hs!wh%s!w<Et2HC!sR$ti2u2HM!s2$u!w9Ev2Z!zw%v!sRC!s+$M!sxEw2Zs!s2$w!sREx2C!zn%x!sREy2C!v+%y!vYEz2C!zn%z!vXE{3Hb!#4/${i2|3Hb!sl%|i2}2H!yu%}i2~2HR!s2$~i301XpB0130i312b!uc$31i321b!s1$2i332s!~?$33i342hd!s2$4i352pv!s2$5i361!tq$36i371!{Z$37i382m!t[$38o").
Qed.

Lemma RZ_st_frame : forall m1 m w pv hd st (b : Z) bs,
  RZ m1 m w pv hd st ->
  sp - 336 <= b -> b + Z.of_nat (length bs) <= sp - 128 ->
  RZ m1 (wbytes m (zw b) bs) w pv hd st.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflSlow6_1p ()) [] "#&hHp%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]S1=Q!s%$g003lg005ES1>g005cS1?Q1:O1g007dS1@f7f6f5f4f3f2O6g00?ZS1Ag01Z3S1Bp,2spg00;DS1C!u,2;bS1D!s4$!s+%!u9&EO1S1FO1!s$,S1GO2S1Hf2O2Q1Ag00@6S1If3g00@SS1Jg00A3S1KQ1:f2O2O1O2Q!tJ&Q!tE&7!so%LO2O2f2Q1@f:f9f8!u4%!u-$ASS1Mg00AnS1Ng00:<S1Of:g00C2S1Pp,1pO1!su$3!ut$D;S1Qg00DZS1R!s8$E9S1SQ1>f9O2g00FLS1T!s5&O7Q1MQ1NQ!sy&G_S1U!sy-!uu,VQ1Q!s%$R!s6%WQ!sz%8O2Q!su%8!su5HfS1X!su'VQ!s[+7!s[+7!s[&g00ImS1Y!s`'K9S1Z!s`%p,2zpp,1Sf6O6!sQ%L@S1[!sQ$!sC$f6O4!s?%MJS1\!s<,3!s<%N]S1]f;f:f6O3g00P7S1^!w,'O4O2!s$,Q1@f<g00QNS1_f;g00RQS1`f6O1f5O3!wd'O6f0!u^&<Q!wK3!vE'!uc&;O2S1a!uf&!s3$b!vF/=Q!w8,!vA%aQ!sH4!vc7:!vc+:!w@+Y!sV&!vY49!vY$Q!vT%=!v>%9!vT$Q1\!s7,3!s7$]f>f=!s4%^f<!vW$9!vE3!tk'>!u54!tk$<!tk+<!y,1>!uC4!ue-Y!sH&!u54:!u5/>!t|%:!u5+!s7+!u5'?f>!s4%^f=!u7%!u5/Q1@f@Q1_f?Q1`f:O1f9O3!ui$<f;!xH-@!uQ9>O2S1c!uT&!s3$d!uW/A!uW4cQ!sH+Y!sH&!uW4=!uW/A!uF%=!uW+!s7+!uW'BfA!s4%^f@!ud$=!uW1!t['B!yQ9?!wd+?!yQ1B!ti6>!ti/B!tX%>!ti+!s7+!ti'CfB!s4%^fA!tk%!ti,Q1@fDQ1_fCQ1`f>O1f=O3!uC$@f?!w@-D!u,9A!u,+A!u,1E!u,6A!u,/E!tt%A!u,+!s7+!u,'FfE!s4%^fD!u:$A!u,/!t7'F!t76B!t7/F!s~%B!t7+!s7+!t7'GfF!s4%^fE!t9%!t7'Q1@fHQ1_fGQ1`fBO1fAO3!tg$DfC!v<%!tS$H!tS6D!tS/I!tB%E!tS+!s7+!tS'JfI!s4%^fH!t`$E!tS,!sl'J!s[%F!sl+!s7+!sl'KfJ!s4%^fI!sn%!sl%Q1@fLQ1_fKQ1`fFO1fEO3!tB$HfG!u?%!t0$L!sw%H!t0+M!s7%I!t0+NfM!s4%^fL!t=$I!t0'!sV$N!sV%J!sV+OfN!s4%^fM!sX%O4!t^%PQ1_fOQ1`fJO1fIO3!t&$LfK!t^%\fP!sr%L!sr+RfQfM!sr%P!t#$M!sr%!sC$SfRfN!sC%Q!sE%O4Q1@fTQ1_fSQ1`fNO1fMO3!sm$PfO!t5%]fUfTfP!s_%T!sl$QO4g00SV!t#$MQ1AQ1Gp,2spO2S1eQ1A!#@:&U6S1f!{v$CQ1D!s%1!#=;%gO1S1h!s2%iO1S1jO2S1kO2S1lO2S1m!t3+g00USS1np,1SO2!tD$Ip,1SQ!#AE0Q!#A@/!t:%EO1S1o!#A?-!s$+2S1pQ1kO2O2S1q!t;%g00V1S1rQ1n!#;p'O2S1s!tC%!s:+g00=]S1tQ1Vg00VMS1up,2ds!sT%vO2S1w!t&$S1xO2S1y!vO-n!#7P'O2S1z!t$'!#7d'!sd${!sd&|O2S1}!sd1X!sd,~!sd'!#40'!ta&WhS20!ta+O2S21!sx%2!s3$3!sx/g00YFS24!s}'!sz&!s7'Q1tg00>:!st&!w;$4O1S25!t#%6!vc'27!tv1Z!tv+28!tv'!s:&!x$4gO1S29!wb'S2:O2S2;!u%&<O2S2=!u%2ZTS2!#<:$!t1%?!u,'!s;'!t>$JQ1KQ1>g00[[S2@g00]7S2A!v8'!s`$BO1S2Cg00^PS2DQ!sD-S2EO2S2FO2!tX&GO2S2H!tU/_nS2I!tU-JQ1r!tU$!s;'!#8]$g00a4S2K!t+1LO2S2M!t++NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2V!~8&mQ2VQ1@fYQ1_fXQ1`fSO1fRO3fWfVfUfT!}~%!sM%MQ1qQ2UQ1@f]Q1_f\Q1`fWO1fVO3f[fZfYfX!sV%!sM%MQ1yQ2TQ1@faQ1_f`Q1`f[O1fZO3f_f^f]f\!sV%!sM%MQ1}Q2SQ1@feQ1_fdQ1`f_O1f^O3fcfbfaf`!sV%!sM%MQ23Q2RQ1@fiQ1_fhQ1`fcO1fbO3fgfffefd!sV$!sM&MQ27Q2QQ1@fmQ1_flQ1`fgO1ffO3fkfjfifh!sV%!sM%MQ2=Q2PQ1@fqQ1_fpQ1`fkO1fjO3fofnfmfl!sV%!sM%MQ2HQ2OQ1@fuQ1_ftQ1`foO1fnO3fsfrfqfp!sV%HQ2OfQQ1^fvfuftfs!#IG&bNS2WQ1>!#>@%wO2Q1v!#7I$!s>/vO2Q!#36+!sE4uO2Q!}r,!sE+=Q2KftO1Q2L!sZ0!{K,Q2@ft!~M$1S2XQ2D!s4%Q2!#;K&!}M$!s=+1AQ2CQ2XO!#GQ/@fzQ1_fyQ1`ftO1fsO3fxfwfvfu!ut%!tx-yO2S2Y!uZ22Y!uS?x!uS>w!uSCw!uS'ZQ2D!s4%!uS5w!uS/Z!uS1!tZ1z!wN;2Y!tr<x!trCx!tr'[Q2D!s4%!tr5x!tr/[!wE1~Q1_f}Q1`fxO1fwO3f|f{fzfy!wE4|O2S2\!u9:\!u9<{!u9C{!u9']Q2D!s4%!u95{!u9/]!w'=}!x_>|!tXC|!tX'^Q2D!s4%!tX5|!tX/^!vi-p+01CQ1_p+01BQ1`f|O1f{O3p+01Ap+01@f~f}!vu3!s?$!u'=!sE%!u-A!sJ&!u1%_Q2D!s7+!u44!s@,!u7&_!vg3!tC'A!tCFA!tC'`!t%&A!tC<A!tC/`!vR0G!vR&FQ1`!sQ&!tu%!vX$Ep+01!si$Cp+01B!v^+!tw'C!twFD!tw'a!t]&D!tw<D!tw/a!y{4!t%4E!t%'b!sg&E!t%<E!t%/b!ux-K!ux&J!ux&E!ux%D!ux%Ip+01Hp+01Gp+01F!yX/!t]4G!t]%!t@&G!tZ<H!tZ-!si2!sA$!s&$2!s\3I!s\=I!s\'!uJ&O!uJ&N!uJ&I!uJ%H!uJ%Mp+01Lp+01!x2$J!#=@$!t8-K!t8=L!t8'g00bhS2c!#Rw$!t>&Q!t>&L!t>%KO3S2d!#\uAp+01PO2S2e!#SI$!s6+f!#Wc,Q2d!#XB7!uc$O2S2g!sc,!s6$hO7S2i!sf1X!sf9NO2!sc,NO2O7S2j!s`$Y!s`'!#R42!vd$O6S2k!sN$[!sN%!sE%!sA$4S2l!sA$\!s>13S2!#LY$]p+01RQ2d!s>+nQ1^!ur$!u:$!tZ$!sr+oO2S2pO2S2qO2S2rO2S2sO2S2t!wO$cCS2uQ1RQ1Wg00d_S2vg00eJS2w!s<%O2Q!#LV%VO2S2xg00ebS2yg00fGS2z!xN$w!xZ$rg00ffS2{!s`$ng00gHS2|!{W$nO2S2}!v[$VQ!s:&!sw$~O<g00gbS30!yD$:!xl%2S31O1S3!#K+$nQ1JQ3!#HV$33Q!sQ&!yo'N!s>%4O1S35!sV-!s7$6O2S37Q30Q2BO1S38!zm'CO2S39g00hGS3:!xH$jO2S3;Q2x!sk'j!ut,kO2!#l%%3<!s/'=!sN'VO2S3>g00hoS3?g00iKS3@!sz%f1O3pB0000i202HapB0120S3AQ3>Q3?!si'!t-+pB1!sF$Bf1Q2|g00iog00jU!t7'O2Q2xeS3CO1S3DQ3<g00k6S3Eg00kVS3FO1Q1?Q3FO1g00lBS3GQ1>!s3%`S3H!s3'm>S3Ig00mbS3J!s;'nMS3Kg00nlS3LQ3Lg00oLS3Mg00olS3NQ1>g010WS3O!xE+3Pg011:S3QQ!s<&!v,$RO4g011aS3SO7g012AQ!t6&Q3MO2S3Tg012cf0f2!u^$13US3Ug0145S3VO2Q2WQ!s6%Uf0f2O2Q3VO3dg015A!tJ%f1O3O4S3Wi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q2xf0i247__arith!s<$4i256__sat3!s6$5i26!s6%2!s6$6!s<'75cstr1!s5$7i28!s5$0!s5$8i294cstr!s4$9O4Q2v!|'$W!#n#&!s%2WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^!zA&!#Xq'4O!|#$_O2S3`Q2yQ!}:1Q2{!|t'~Q3^Q3_!|}&!sX%aO<Q32Q33Q35Q37Q38Q39Q3;Q3=Q3AQ3BQ!yj$Q3EQ!y`/Q!y[&Q!yV&Q3I!x<,KQ!yB$Q3MQ!y8$Q3RQ!x{+!tE%bO4Q3SO7Q3TQ3W!wn%!wb%!wY&3`f!vb%4!w-%!w:/!w1%!w$%!vx'!ys$5`S3cg016hS!y/$7D!y/$>O2S3eQ1Rg017dg0199p,1Sp,2spp,1p!#72%2dsO6S3fg01:P!s_%!|r$nO4S3gO4S3hQ3dQ3eQ1WQ3fQ3gO4O2g01;0S3iQ!#6g$R!#:AEQ!#8t-QO2p!#<7/EQ!#5P-LO2S3jO1S3k!#4x,!s7$lO2S3m!#5S2O!#5S$nO1S3o!sY-n!s>%p!xPz!~G%!uh%O2S3qg01<@S3rQ3q!xZC1A!vJ,!sh'!xlCS3s!xo/S3tQ3kQ3mQ3oQ!u[=p-0!t|$!ua1g01<gS3uQ1>f!u3$v!uk'g01=ES3w!up7g01=iS3x!v49!vK@PQ3Qg01>MS3y!vV$3O2S3z!vF&g01?0S3{!sh7f3O6S3|!sK%TS3}Q3L!wbDPQ3rQ!t,+S3~O8!wR;i2:4__x1pB012:i2;4__p!s4%;!v[&1M!#;I$f0O2f!#Cc%1n!vW$40!#:Q,:!s+$;f0Q1x!{{+ffO3!xGA!xD/!xAC:!#5]&7O1S4!tP$2!#=D+41!#=D+fQ1V!s7$S43!#=O'44!s/'5!#<j%!#=:$41!#=:+!#=4%46!#=4/!sk,!#=4%47Q3DQ44f4Q3CO1S48!z+,!s%$g01@6S49Q3Fg01@VS4:g01ABS4;!sD%AkS4<!sR$WO2S4=Q!s?$Q!s:&!$#z%2S4!s9+RO2S4?O3S4@O3S4Ag01BTS4BO2!{F'O3S4C!{K-C@S4D!y$$!{Q$2O2S4Ef1Q!s;&!~N%f3!sE&3O2S4FO4O4!~a,w!{SV!{H%!$&C%2S4Gg01C^S4Hg01DES4IQ!#8p%!sO%gO2O3S4J!zl'4KQ!{L+!tM:!}9:!|O95O6S4L!u&@g01DhS4M!tg$zQ4JO3S4NQ3rg01EKS4!#:f$RQ11Q1i!w,%P!t}&O7Q!}JH!t',!uu%qQ4GO3O3S4QQ3rQ!t1,8O3S4R!v'+SO8!}s=!}k'<4__x2!s4$<i2=4__x!sB%=!~#1!s%$2WQ1>f!#lp%f2O2O3Q1Mf4!{P$I!s?+!x|$TO2!#k{&4U!sG&2!sG$!#7]$f3O2O2!|+1!~m1<!s+$=!~y,s!#\v+!#;g+[O2!#38+PfiO!#3$$4i2>!#Ba$!#32$>!#3J4i2?!sH%!#3f$?!sN-!#3`OD!}u0!|T,!|:&!|E$!|?&O4S4V!|1D!#8uV!#<B$GO2S4W!y+$G!#<8'!{B94O6S4X!zB/!}gUg01][S4Y!u]$GQ4WO3!#95/!t&,~!zJE!zB%!z4%S4Z!z7-!#W6$Gf1O2!$8i%Q1Bf2!ue&[!#9O,2!ycB;S4\f0Q1l!#CV$+01Tfn!#B8$!y1%!#9aGS4]!y&B42Q45Q46Q!#8:&Q!#833!y?:4F!#6BE!y79!#4XA!#63&D!#6\'^!y?$!#4=6!#7bU!#4T+GO3S4_!t&$!y0%^!z]'LO2S4`O3!y54!t#@!sq%!#5-&!y_P!#4s%S4a!wA01Mf3Q1Af!#4P&!#4n&!yt%Bf3!ty&b!sA+2!#5'$c!#4^KS4df0Q1e!$@'%J!#Ht+VO2!#]=$Wfqp+01S!#4`&!s+$>!z?:!#4L;S4e!zKB!um,!z9+9Q3FQ4:!#>v/3ZO2S4f!s:1YO2S4g!s:'=Q4>O3S4hO3S4iO3S4jQ4BO2!sw4!sl2XO2S4kQ!#?h$lO3Q!#?`2mO3!{s3!#?c,4O2S4nf2!#6D-o!#?r+!sJ$5O2S4p!#?w'6O2S4q!#?wEg01EnS4r!{W[!{I%!|i&EO2S4sQ4WO3S4t!#5f4S4u!szBN!{R$t!}IL!#A$E!u:F^!u7'!w0$vO3S4w!}v-sQ!}k-S4x!tAat!t$$^!su+y!su+!wLXQ!su0!sSBw!wU2z!#3V$S4{!#3]Pi2@4__x4!s4$@i2A4__x5!s4$Ai2B4__x6!s4$!}46g01FRS4|!#3`$Q1Bf4!#:h%}!s-$f0O2S4!$0D%f0!#B2%5O2S50O2Q4}O2O2S51!#Bl%!#B2$Vf6!#Bl$!s[$4!sU%2Q1Bf6Q!$L{$S5!sD%Bf7!t5%!sI$4Q!tW'f4!#B{-5O2O2f6!#5V'6f7O2!}?$55!#5W3!#5cB@!s+$A!s+$Bf0!#CL+!#5s4RO2O1S56p+01S!#Ck+W!#Ck-6fLp!#hz&PO:!#6;,!#6%-!#[:0@i2C2A!x>%CQ2cQ2iQ2tQ!#i5$3X!#_R&RQ3X!#Oo+C!$8Y,57O2S58!#^r9RQ1nQ2}Q3XQ57!#^r%!sX%9!#^r~!#^r'P!#^r+!tE%:!{v+!#Y>958!#^rP!v@&3XQ!#b4&57!#`-$5;!v39!v&%59!#b#%!#at~!#at+5:!v$$!#aiC5;!#aiRQ3cQ!#`c'3X!#`c+Q!#`^-!#s202eQ2fp!#`@/A!#JlF!#dpdrQ3R!uzC1A!tu$V!#_#D!v&/S5<!#^|\Q!#^m+!#LlR~Q3|!#Jp1!#7VE;S5=!#\z,A!#\z-!#\p6S5>f0Q1|!x8+fb!#\sm!#J5G!#B%/g01FlS5?!s1%GU!sK$VO2S5@Q4=O3Q4@!#B,45A!#B'7!s+&Ff3!#B#,5B!#B6-!#Q`-!#Zh_4GQ4H!#?<&5O2S5C!#<c&5D!#ZCY!#LNB!#Xv2RQ5CO3O3S5E!#LW;!svQ!#Yn%5F!#KX/S5G!#K[V!#YP6f2O3Q!#X},4T!#XqMS5Hf0Q1z!#Xt6ZO2!{9,Lfe!#K:`Q4]Q!#K=e!#JD&!{E$Q5@Q4gO3Q4hO3!{:'4mO3S5I!{5?qf4!z~-!{21!sI&p!{X1J!{BE!#E`9!#I5B!z#&!#I5L!{rE!#H<D!#Gga!{3&!#Gg'!#G:'5K!{<V@!#G&$!#Fz:Q!#F5+f6O3Q53Q!#EY050!#EM%!#E=bS5L!#E@4!#E-3V!{}/6fH!#E-9!{o<O@i2D2A!#8p$DQ2cQ2jQ2s!#E-&Y!#E-,Y!#E-'25O2S5M!#DyBYQ25!#Dy%!sX%N!#Dy~!#Dy6!tE%O!#B&CM!#DyXY!#Dy'25!#Dy%P!#Dy9!v&$5N!#Dy~!#Dy4O!#DyIP!#Dy`Y!#Dy9!$8E02gQ2h!#Dy+f|Q!#BfHQ5=Q5>f0Q22!sy+f^!#@b~!#@b5!#?w9!#sL&2Q5B!#?bzFO2S5Q!#=@'R!#?b~!#?b0Q!#>j$S!#?b:!#>tXQ!#={$~!$Ir+!#4|+YO!xR-Hfa!#={~!#={;!#=D:nf2!#=I+6!xY,!xg$!#=&~S!#=&R!y:,!#;Ie5Lf0!wr,!#9}9U!x#/6fD!#9}9>i2E!#t`$!x/%E!w{5O@i2F2A!sV%FQ2cQ2kQ2r!#:/&[!#:/,[!#X7/2!#X:+O1S5TO2S5U!#:AB[Q5T!#X<&!sX$V!#X<~!#X<7!tE$W!#7JCU!#:AX[!#X<+T!#:A%X!#:A9!v&$5V!#:A~!#:A4W!#:AIX!#:A`[!$9y/H>!#:C+!$K$6N!#:E,x!$KT$!sT?O6e!#:gP<!so+fV!#:gO28e!#:k_!#Wsl|!#9DI!#Bf%:O2O3S5Y!#Q}W!s]&!#v>+!#Y,F!#Y&'f1!#hW'2:O2S5Z!#v21!s=$!$4S2!$76+28!wt,Y!wt0!#:/T1!$qV/g01IPO2S5[!tL$eQ4]!#[#$!z=$!s7$e!sY%!s7$Q3lO2S5\!sS&!#:uL!#Ql+i!#uC8gQ!#u&5O3S5]!#;P2o!#}w%S5^!#;4Y!yMF!#qk%v!#t5$5_!$&u6!yFE5_!#;wK!tbGGQ4^O3S5`!#s],vQ!#~J7!t3V5!#~a$G!sr3!#RnWY!sr2!sS@`!vw0!#S@$!#>pT!z-1!#rx,3!#rx$5a!s-&bf0!}0%5ZQ5a!}='4c!#sL%L!}O+Bf5!#rD$3O2!#Sf+3!}c$f4!sj&!sD$!#Sm9!#Sg7f0!#@O1!~8'6!#@@,7!~B-Ei2G!#@@$!s<%G!~46!tl%5[!}m&!s3$\!$}0,O2eO>i2H2A!~~%HQ2cQ2lQ2q!#@d&]!#@d,]!#@d/5O1S5cO2S5d!#@ZB]Q5c!#@Z&!sX$e!#@Z~!#@Z7!tE$f!#=cCd!#@ZX]!#@Z+c!#@Z%g!#@Z9!v&$5e!#@Z~!#@Z4f!#@ZIg!#@Z`]!#@Z/JYQ1=Q2LQ1=!$g8/S!$g8%N!$0y$MO3S5h!%%g-!%E070O2S5i!%;Y%!s3$jO7i2I1!$__$Ig01K7!$nD+NO1!tF+!tC%!t/=5iQ5jO7!sn%ftQ2L!%Bb$!sb'R!sb>2M!ta%Q2LO2S5kO7!#Vg+S!s^A5kp!#CX'f0!$V+/MO2S5lO1S5m!#<f$Q1JQ5lO1O2S5n!$V%2P!s>%oO1S5p!sV-o!s>%qQ!$Sj0Q5mQ5nQ5pQ5q!#D@DN!u;,fR!#DAO!t5A!#X&C!{X3!$B{[4X!#<5A_Q3Q!#D&74S!$AON!$AL-f!#6$$If0f!wJ$r!#C`2!$+>,2!$H;4!#8p0;f0Q2JQ2M!wQ-UO4!wQ-!#CvT!xrG4ZQ!$Bq2Ufo!{x$!$BqN!xwYQ4aQ!$=>;W!$=>&Xfrp+01T!#Z,a!tpA!#Y|2!#ER7!#Y]}!$BD%!#Y]54{!#Y9Z!uK34|Q!$5-$5r!$4u%!#@f&!$3`$s!#A-%!#A=-6!#A=$4!#A=0!{@-4!$53$tf5!su+5f6O2S5u!#AUR!#n>$!#A[&!xz/S!xz'T!|017p!$v8&QO!xV%4i2J!#Ah$9!s6$Ji2K7!s6$1!#;=$K!y15O@i2L2Zi!s4$L!#9S+!#8p$[!#:t+R!#:t%M!t[%LO3S5v!$x5'NO4ei2M2A!s}%MQ2cQ2mQ2p!#BF&\!#BF,\!#BF/gO1S5wO2S5x!#BFB\Q5w!#BF&!sX$y!#BF~!#BF7!tE$z!#?OCx!#BFX\!#BF+w!#BF%{!#BF9!v&$5y!#BF~!#BF4z!#BFI{!#BF`\!#o=8!%F9,!#?T136!wo$d!$-i$KSf0O1g01L3p!$n$$Q1nO4i2N1i!~|$!#\T-pQ!$kYH!#>p+G!tW,!#>pQ!#otd!#4{%!#VD1kQ4A!#VD3!$%/>!#ju&5!$%%,!s2/2!#pt15!$%E+!sM-!#kG%!sQ9!s6-F!sQ%!#qO_!$m3%!$e{'!#D&%|!zI&S5}!#Vih5|O3Q4H!#_,&!t>%hO2S5~!s4'6O2O3S60!tI'61!#rwY!$^\97O6!#`qI60O3S62!#`i:!$e\$!#nC_;!z<61AQ1nf4!%$x$1>!$WI$5O2Q5s!$ej$7!#;R%2Q52O!$X6-5t!$3W6!$&tH;f0Q2?!%6l%XO1Q2E!%6j5X!%6j$!}X-<f@fUO9!}\-!#t|~!#t|-!}b9!$W<$[O2S63Q4j!$3t'!sM163!#aO8!~3D!$W%$7O2f8!~--4!~:>8!s`08!s`1!~A04pf3!sc5q!~<I!#DJY!{D&!#w%M!~gD!}f-!$T&$!#wM`i2O4__x!#Se$Oi2P4__x8!s4$PQ!y+<!#Ee&1If0Q5u!$Sc'!|l&8!|l/3f9O2Q1If7f8O2S64!$Ss$5u!$SX%!#F2-8!#F2$6!#F2-5!#F2-6O2O2!%w[$AQ64!$St$!$5D=!$5JI!s+$O!s+$Pf0!}]&T!}]'!#a11!}j1T!}j46f8f<p!#aM+=!}t-Gi2Q!#Fc$!}T%Q!}f5O@Q1\Q!#Et/3ei2R2A!~M%RQ2cQ2nQ2ofk!%?=&p+01Qp!#ZM$Q1Mg01^>S65!sB$O1Q1Mp,3ROM!s6,g01SMS66g01[ZS67p!#[8+S!sL%!sn&TUS68!s8$Q1HQ1GO3Q19g01VcS69!xS$;p,3memf0O!zX$1:O1S6:O3O1S6;Q!sK++01Tf1O1Q!sB%!wb%i2S1x!w=$SO!%Ir%!uG$TQ5h!v`$O3f0Q!u?%T!u?2U!s6$Q66Q!u5%Q!u5%V!sB%3!sB$!u0$U!u0-Q!ta2W!ta4!t\1!t>-V!t>2R!$hZ%!sB%!t>-V!t>>X!t>>!ur&X!#Ky%W!#Ky%!t6&Q!%IA$SO3f0!tc,X!tc2U!sS%Zp+01Y!tc/Y!tc>[!tc@!t+-V!t+%[!t1$!t+/Z!t+>\!t+<!ug&\!ug&[!ug&!t4&U!ug%W!xq%!tQ'X!sC%!s_%!tQ/]!tQ>_!tQ>!sf'^!sf>`!sf:!u7&`!u7&_!u7&Z!tr%Y!u7%[!u7%8!sP&!t3<c!t3:g01W<!sG$p+01b!ut,!u+$f|!#by/\O2S6<O1S6!%Fd'JQ!s7%>O2S6?!#b|2_O1O2S6@O1S6A!sY-@!s>%B!#\mNdf~p+01a!#\mO6=Q6?Q6AQ!t:8!#\mVf!#Vq&gp+01B!vY$!#\pa1!$XS%!w9%0O2Q1rf0!#|O%^!tL0]!%S4$S6CO2O2g01XYp!yY%!wo0^O2S6DO1S6E!w<-D!sa%F!wl3a!s>%GO1S6H!sV-G!s>%I!wl;!#F~2!#N95!$tN'?!$PK,!#}~4@!#}~66J!$@+A!s614!#Mc%!#N434!s65n!#N4I!%'xVy!vw$9O2S6K!#{9M4GQ3Q!#L,%6KQ5~O3S6LO!#~kg6L!#~]+3zQ4`O3S6MO!#~`e!sz,WO3S6NQ3rQ6KO!#~nI!v}V!t1%!vr+S6O!vuG!uc+O!%0F;6O6!$#MZ!#Ot9MQ1Af!%AU%rf1Q4cO2O2S6PQ1AQ!#e'$1!$rc&6QQ1AQ4[f4O2S6RQ4|!$dF%5a!s9%SQ1rf4Q4b!#Ey&!#EaQ;f0!s{+p,1S!&?v$rf8Q1pO2!#G8%!$e`$!$r-&!sH,w!sH2U!sH4{!sH2X!sH321!sH1!%~`&!sH-6!sj2Z!sH4;!#>r&1A!#G8,!tT,!%}X/!#Go0gO!%d7'!s$1!#6]/eO2O1S6Tp+01ff8p,2sp!#gs$b!#87$8!#87,!#`IB3i2T2Hx!y4$T!s+$Sg01ZP!#?R%^!#?R%Q6>O3e!#:HA!#;\$!#6k/C!#5tR!sL%n!#RO-!#6-&!%4KE!#\3g3z!#\3'5`!#4-3!#6U?zQ3r!s[,!$2+c!#PY$3!#PY-1!#o4$cO!%3J%5s!$f^G@!#O9'e!#Yp:e!z;%fIfM!#>i/!#@LB19!#>W,g01]1S6UQ18f0O2S6V!{^$Q6VQ!#>L$f3f1Q6EQ6FQ6HQ!#=M<!u~0!#<S,!$;CD!#7WV!%:+%!#;KOw!#;=h!%,,$!#;/h!#9n%^!sr4!v19!#:5H!#>+%NQ4W!$<_'!$:Jg6PQ6QQ6RQ1MQ!#91&5bO!$9KQQ!#5_%Q!z3%8O2!#5g47!{5MO2!#5a-O;i2U3_H!s;%Ui2V2MF!s2$Vf1f0O2n20110!s#$12!s/&i2W1H!sK$Wi2X3_H!%W=$X!sX=!sS'Y3_H!s3%Y!sSEZ2_!t4%Z!sR?212Wfj!#6C$!s$'!%v/%!%q@&!%q336ei2[3Hol!t,$[i2\3Hao!s3$\!t:+0!tf;]4Eout!s4$]!sTE^3Ein!s3$^!sSE_2Lh!s2$_!v=E`2Lp!s2$`!sREa2Lw!s2$a!viCi2b3HIN!sS$bi2c4HOU!yB%c!u5Ed5Hstrm!s5$d!tdEe3HPB!s3$e!sSEf3HHD!s3$f!sSEg3HPV!s3$g!sSEh2HW!s2$h!sREi2HS!s2$i!sREj3Hs!wh%j!w<Ek2HC!sR$ki2l2HM!s2$l!w9Em2Z!zw%m!sRC!s+$L!sxEn2Zs!s2$n!sREo2C!zn%o!sREp2C!v+%p!vYEq2C!zn%q!vXEr3Hb!#4/$ri2s3Hb!sl%si2t2HR!s2$ti2u2b!uL%ui2v1b!s1$vi2w2s!~$%wi2x2hd!s2$xi2y2pv!s2$yi2z1!tZ%zi2{1!{C%{i2|2m!tD%|o").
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
  ltac2:(KReplay.run1z (kr_t_DeflSlow6_1p ()) [] "#'Ypp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]S1=Q!s%$g003lg005ES1>Q!s%$g007dS1?f8f7f6f5f4f3O6g00ASS1@g00?ZS1Ag00USS1Bf3O2S1Cg00V1S1Df3g00VMS1Ep,2dsO1O2O2g00bNS1F!t'$1_NS1Gf2g00U6S1Hg00;DS1I!ud$!u\&JQ1IQ16O1S1KO2S1LO2Q1Gf3Q1LO2O3f2Q1?f;f:f9!ts%O6Q!th$AnS1Mg00:<S1Nf;g00C2S1Op,1pO1!sz$3O1g00D;S1Pg00DZS1Q!s8$E9S1RQ1>f:!t}$FLS1S!s5&O7Q1@Q1MQ!sy&G_S1T!sy'JQ1P!s%$Q!u0%UQ!sm%9O2Q!sh%9!sh5HfS1V!sh-!s['8!s[+8!s[&g00ImS1W!s`'K9S1X!s`%p,2zpp,1Sf7!uu'L@S1Y!sQ$!sC$f7O4!s?%MJS1Z!s<,3!s<%N]S1[f<f;f7O3g00P7S1\!vs'O4O2!s$,Q1?f=g00QNS1]f<g00RQS1^g00@6S1_Q!v/'g00=]S1`Q1Jf7O2S1aO2O1g01_nS1bQ1Uf6!x/$;g01`kS1c!w&$f7f5O4f9f8O6f0!vG&=Q!x#3!w-'!vL&<O2S1d!vO&!s3$e!w//>Q!wl0UQ1dQ!sH4!wL7;!wL+;!x%+W!sV&!wB4:!wB$Q!w=%>!w#%:!w=$Q1Z!s7,3!s7$[f?f>!s4%\f=!w@$:!w-3!tk'?!u54!tk$=!tk+=!yn1?!uC4!ue-W!sH&!u54;!u5/?!t|%;!u5+!s7+!u5'@f?!s4%\f>!u7%!u5/Q1?fAQ1]f@Q1^Q!y+-Q!y#%;!sM$1Q!xw%:!xw$?Q!xr%>f;f9O4f=f<!xr-A!u{9?O2S1f!u~&!s3$g!v%/B!v%4fQ!sH+W!sH&!v%4>!v%/B!up%>!v%+!s7+!v%'CfB!s4%\fA!v6$>!v%1!t['C!y{9@!x6+@!y{1C!ti6?!ti/C!tX%?!ti+!s7+!ti'DfC!s4%\fB!tk%!ti,Q1?fEQ1]fD!wj9?!wj0>!wj$C!wj&Bf?f=O4fAf@!wj-E!uW9B!uW+B!uW1F!uW6B!uW/F!uF%B!uW+!s7+!uW'GfF!s4%\fE!ud$B!uW/!t7'G!t76C!t7/G!s~%C!t7+!s7+!t7'HfG!s4%\fF!t9%!t7'Q1?fIQ1]fH!vf9C!vf0B!vf$G!vf&FfCfAO4fEfD!vf%!t}$I!t}6E!t}/J!tl%F!t}+!s7+!t}'KfJ!s4%\fI!u2$F!t},!sl'K!s[%G!sl+!s7+!sl'LfK!s4%\fJ!sn%!sl%Q1?fMQ1]fL!ui9G!ui0F!ui$K!ui&JfGfEO4fIfH!ui%!tZ$M!tI%I!tZ+N!s7%J!tZ+OfN!s4%\fM!tg$J!tZ'!sV$O!sV%K!sV+PfO!s4%\fN!sX%O4!u0%QQ1]fP!u09K!u00J!u0$O!u0&NfKfIO4fMfL!u0%ZfQ!tD%M!tD+SfRfN!tD%Q!tQ$N!tD%!sC$TfSfO!sC%R!sE%O4Q1?fUQ1]fT!t_9O!t_0N!t_$S!t_&RfOfMO4fQfP!t_%[fVfUfQ!t1%U!t>$RO4g00SV!tQ$@Q1AQ!#B>%!#E&+;bS1h!s4$h!#BX-iO1!s$/S1jp,2spO2Q1A!s0$Q1HQ!#B~%h!s%1!sh&k!s`'lO1S1mO2S1nO2O2S1o!t]-Bp,1S!s|$Q1_p,1S!tp2Q!tk0!t/%iO1S1pO1S1q!tt1!s$$2S1rQ!t9's!t9'DQ1B!#?/'O2S1t!tA%!#?C,`!uF$!#F-+S1uO2S1v!ss$S1wO2S1x!u1/!wt+O2S1y!sv'!x0+uO2!sa&zO2S1{!sa1V!sa,|!sa'V!tY/g00WhS1}!#Gf,S1~!sx%20O2S21!sx/g00YFS22!s}'!sz&!s7'Q1`g00>:!st&!w+$4O1S23!t#$24!vQ'25!tv1X!tv+26!tv'!s:&!wq4kO1S27!yJ+28O2S29!u%&:O2S2;!u%2ZTS2<!|U$!t1%=!u,'!s;'Q1_g00@SS2>g00A3S2?!#Ka$[[S2@g00]7S2A!vB'!sj$BO1S2Cg00^PS2DQ!sD-S2EO2S2F!w_'2GO2S2H!t_/_nS2I!t_-J!yQ$_Q!s;+!#:u$g00a4S2K!t+1LO2S2M!t++NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2V!#3&%oQ2VQ1?fZQ1]fY!~p9T!~p0S!~p$X!~p&WfTfRO4fVfU!~p%!sw%@Q1sQ2UQ1?f^Q1]f]!t$9X!t$0W!t$$\!t$&[fXfVO4fZfY!t$%!sw%@Q1xQ2TQ1?fbQ1]fa!t$9\!t$0[!t$$`!t$&_f\fZO4f^f]!t$%!sw%@Q1{Q2SQ1?ffQ1]fe!t$9`!t$0_!t$$d!t$&cf`f^O4fbfa!t$%!sw%@Q21Q2RQ1?fjQ1]fi!t$9d!t$0c!t$$h!t$&gfdfbO4fffe!t$$!sw&@Q25Q2QQ1?fnQ1]fm!t$9h!t$0g!t$$l!t$&kfhffO4fjfi!t$%!sw%@Q2;Q2PQ1?frQ1]fq!t$9l!t$0k!t$$p!t$&oflfjO4fnfm!t$%!sw%@Q2HQ2OQ1?fvQ1]fu!t$9p!t$0o!t$$t!t$&sfpfnO4frfq!t$%HQ2OfQQ1\fwfvfuft!#=m%FQ1>!#DC%xO2Q1u!#;~%!s>-wO2!#7$,!sE4vO2Q!#5g+!sE+=Q2KfuO1Q2L!sZ0_Q2>Q2?Q1>Q2@fuO1O2O1S2WQ2D!s4%Q2!#Aj&AQ1B!s=,1AQ2CQ2WO2!s$,Q1?f{Q1]fz!vA9u!vA0t!vA$y!vA&xfufsO4fwfv!zI%!uJ-zO2S2X!v+22X!u}?y!u}>x!u}Cx!u}'YQ2D!s4%!u}5x!u}/Y!u}1!tZ1{!wx;2X!tr<y!trCy!tr'ZQ2D!s4%!tr5y!tr/Z!wo0p+01@Q1]f~!wr9y!wr0x!wr$}!wr&|fyfwO4f{fz!wr4}O2S2[!uf:[!uf<|!ufC|!uf'\Q2D!s4%!uf5|!uf/\!wX=~!y4>}!tXC}!tX']Q2D!s4%!tX5}!tX/]!w>2DQ1]p+01C!wA9}!wA0|O2O3p+01B!wD%p+01Af}f{O4!x2$f~!wJ3!sH$!uX=!sE%!u[A!sJ&!u^%^Q2D!s7+!ua4!s@,!ud&^!w<3!tC'B!tCFB!tC'_!t%&B!tC<B!tC/_!w#0H!w#&G!w#8!sc%!w&-!vO&!w,%F!w,,E!sP$p+01@!w3%!tF$C!w6+!uO'D!uOFE!uO'`!u5&E!uO<E!uO/`!{$4!t%4F!t%'a!sg&F!t%<F!t%/a!vP-L!vP&K!vP<F!vP3E!vP'J!vP,I!sP$!v2%!vP$Hp+01G!z`/!u54H!u5%!tp&H!u2<I!u2/!si1!sA$!s&$2!s\3J!s\=J!s\'!uz&P!uz&O!uz<J!uz3I!uz'N!uz,M!sP$!uB%!uz$Lp+01K!uz%!th-L!th=M!th'g01b>Q1PQ1UO1S2bg00d_S2cg00eJS2dQ2b!#js&!s%'2bO1S2eO1S2fO1S2gO1S2hO1S2iO2S2jQ1D!#QH&!#Q<$2k!s6$5O1S2lO2S2mg00ebS2ng00fGS2o!tg$dQ2>Q1Dg00ffS2pQ2bQ2kg00gHS2q!sH$kO2S2rQ2iQ2lQ!s:&!sw$sO<S2tg00gbS2u!u`0NO1O2S2vO1!v:'>Q2v!xr%uQ!#Kn$w!sA'CO2S2xg01cZS2y!vG$Q!#oV$AQ!}^%M!s3'!s>$S2z!s4'G!xG&LO2O2!#rA$!s+%g00hGS2{Q1JQ1mO2S2|!#Rh&JO2S2}!sh'mO2!s?'n!si'S2~!s/&3!xJ'!s\$31g00hoS32g00iKS33!t,%f1O3pB0000i202HapB0120S34Q31Q3!u1+n!tq-!sF$5Q!to&KO2S36Q!td,K!td,L!td+37!s/'8!t#&!tO&K!tO,!tI'9!sH&2z!tA1:Q!w$%S!w$2SO2Q!vu2U!vu6f2Q2qg00iog00jU!v8'O2Q2}eS3;O1S3<Q37f5Q!s3%=Q2~g00k6S3>g00kVS3?O1g005cS3@Q!s3&lBS3AQ1>!s3%`S3B!s3'm>S3Cg00mbS3D!s;'nMS3Eg00nlS3FQ3Fg00oLS3Gg00olS3H!#vc$0WS3I!{$+3Jg011:S3KQ!s<&lO2S3LO4g011aS3MO7g012AQ!t6&Q3GO2S3Ng012cf!up'13US3Og0145S3PO2Q1FQ!s6%Uf0f2O2Q3PO3dg015AQ1>Q1Bf1O3O4S3Qi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q2mf0i247__arith!s<$4i256__sat6!s6$5i26!s6%4!s6$6S3Ri27!s9%2!s9$7i28!s6%3!s6$8!sO%i29!s<%5!s6$9!su':!s<%7!s6$:i2;5cstr0!s5$;i2<4cstr!s4$<O4O2g01TUS3Sp,3memg01dK!um$>g016hS3Tg017D!s9%O2S3UQ2bg01dhg0199S3Vp,1Sp,2spp,1p!#fu%2dsO6g01:P!s_%!y}$BO4S3WO4S3XO3g01f6!sC&3XO3!#PW$[p+01T!{5$!~v$O3Q1@g01^>S3Y!sB$O1Q1@p,3ROM!s6,g01SMS3Zg01[ZS3!sl$PO1!{j$!sL%3Q1@Q3!s{$Tg01Z3S3\!#aA%jO2S3]Q1jO3Q19g01VcS3^Q1FQ1;!v3%f0O1g01?TS3_Q1:O1S3`O3O1S3aQ!sP++01Vf1O1Q!sB%!||%i2=1x!}p$=!#A>/V!#:p%U!#:p;P!#:p2O!#:p&T!#:p+!uF$Pp+01N!#:p$Rp+01QO6f0Q!vN%V!vN2W!s6$Q3ZQ!vD%S!vD%X!sB%!vD-WQ!v2,Q!u^2Y!u^4!uY1!t>-X!t>2T!t>%!tj$X!t>/X!t>>Z!t>>!vo&Z!vo&Y!vo<T!vo3S!vo'X!vo,Wp!z>'R!vo%Vp+01UO6f0!uJ,Z!uJ2W!uJ%\p+01[!uJ/[!uJ>]!uJ@!t+-X!t+%!uT$\!t+/\!t+>^!t+<!vN&^!vN&]!vN<X!vN3W!vN'\!vN,!tp%p!z#$!vN$Zp+01!#_N$!u8+Z!u8%_!tF$!u8/_!u8>a!u8>!sf'`!sf>b!sf:!uv&b!uv&a!uv<\!uv3[!uv'`!uv,!uJ$!xg$Z!uv%^p+01!#aD$!tr%b!tr>e!tr:g01JYS3bQ!#PG-bO2S3c!s9$!#},%!u9&e!u9<`O2O2S3d!u</_O2S3eO3S3f!$,rAp+01dO2S3g!#{J$!s6+h!$$6,Q3f!tG-JQ1Uf0!sU%!vC,c!tZ$!v<$O4S3iO2O7S3j!sj1!#|m03c!tB,!uo$k!#|l,!sV$!#y]2p+01a!#y`,Q3f!sB%!s>$4S3l!sA$Z!s>13S3m!s>$!zg$fQ3f!s>&Q!xD%dQ3i!tR$!sm&!#58$!s$'i2>1zpB012>g00bhS3n!w`0d!w`<_!w`%o!w`/^O2S3pO3S3q!w`FcO2S3r!vD,c!$/p/Q3q!w]2!vq+!w^,!uK$!{$$]O4S3s!w^%t!sk1!$%M5!v&%2!tJ,a!s`%u!wh-q!wh9`O6S3v!wk-q!wS+`O4S3w!wk'!s>/3S3x!wk,eQ3q!s>+y!wn&cQ3s!tX$!sp+zO2S3{O2S3|O2S3}O2S3~O2S40O2g00cCS41Q1UQ2bQ2cQ2d!s2%!#I'%J!#EH$42Q2nQ!#M}0Q2p!v#$J!#M_%1JO2S43!#N4$Q2rO<Q!#M`1`O1O2S44O1S45!#Mc+44!s>%6Q2wQ2x!#IL%_!#M6$47!#IO+_!#IO4a!#IO5S48Q2|Q30Q34Q35Q36Q38Q39Q!#JP'e!t&&9!t&,e!t&5g!t&8:Q3<Q37Q3=Q2~Q3>Q3?O1Q!#Iv%Q!#Iq%Q!#Il%Q3C!#HR+EQ3F!s%$GQ3HQ1>!#I3%!vV%;Q3KQ3JO4Q3MO7Q3NQ3Q!#H+$!#Gx$!#Go%42f!#F>$!#GJ$!#Fo$!#Gf$7!#G9-!#G/-!#F}$!#Ft$!#Fl&!xY&!#TJ$2iO1S4<!xa%!#Sr%hQ14O1O1S4=O2S4>!xn9!xZ'Q4<Q4=!xw&!sX%?O<Q45Q!xD+47Q!w^>49Q!vxpJQ!#M3'!t]%@!vxD>!vxiO4g015`S4AQ3TQ3UQ1Ug017dQ!#J>=S4BQ3WO4!sX&2bQ!s7&S4CO2g01;0S4DQ1N!z{&!#5j:3gQ3hQ3dQ3ep+01W!}73a!|w%EO1S4F!}7-!s7$GO2S4H!}:0`!|6&I!|6,`!|65b!|68J!}:Bf!t&&K!t&,f!t&5h!sL&L!t,3M!}=t!vj%O2S4Ng01<@S4OQ4N!yMC1A!wL,!sh'!y_7S4P!ybSS4QQ4FQ!wZ+4IQ!vt>4KQ!v31p-0!uT$!v91g01<gS4RQ1>f!uc$S!vC'g01=ES4T!vH7g01=iS4U!vd9!v{FBO2S4VQ3Kg01>MS4W!s<$3O2S4X!w%&g01?0S4Y!ss7f3O6S4ZO7Q3_Q3F!x@C4VQ4OQ!t$+S4[O8!x0;i2?4__x1pB012?i2@4__p!s4%@!va&1!$3@%f0O2f!#d@%1B!v]%\!#F,,?!s+$@f0Q1w!}[+f|O3!x}5!xzS!xwB!#_b%IQ17O1S4]O2S4^!#_j+4]!#_j+HQ1J!s7$S4_!#_u'4`!s/'a!#_u/4]!#_u34b!#a@/!sk,!#_}%4c!~K6!}}'d!~K,h!~K5j!#3O7e!{;,4`f8!#_s$4f!{H,!#ZB&@6S4gQ3?g01@VS4hg01ABS4i!sD%AkS4j!sR$UO2S4kQ!s?$Q!s:&!$Ta%2S4l!s9'QO2S4mO3S4nO3S4og01BTS4pO2!|b'O3S4q!|g-C@S4r!s{$!s+%!|s$!{J$sf2!#4B&O4f!#4N'O4S4t!#4S'!}19!{PB!|W%2!#4j'ug01C^S4vg01DES4w!sL$;!sO'4O2S4xO3S4y!#50'!|`&!tM:!~S:!}^:5O6S4z!u&@g01DhS4{!tg$XQ4yO3S4|Q4Og01EKS4}!u$&11Q1l!w'%~!tz&O7S50!~aJ!t-+!ux%NQ4uO3O3S51!~z$!t4+8O3S52!#30&53O8!#32<!#3&&A4__x2!s4$Ai2B4__x!sB%B!#3>0!s%%FQ1>f!#|$&2O2S54O3Q1@f4!{d$_!sB+3O2S55O2S56!$<v&5!#F}$_f2!sJ$!#9X$f!$=D$58!}41!#450A!s+$B!#4A+t!$%$+!#L+'22O2!#4X+fp+01@O!#49$4i2C!#dn$!#4O$C!#4mWCi2D!sl%!sB%D!s+$!#5'H!#:|B!w+,!~U$Q4h!~2'!~;&g01FlS59!s1%GUQ!#H<&5:Q4lO3Q!~=$5;O3Q!~525<!#?1'!~&/!w<$=!}v05>!}vC!|O;[!|R;4O6S5?!}P\!#;`Fu!~['4z!#<BQ!|e2;!|e+!#H/&!|NE!|F%!|8%i2E4__p!|Z%ES5A!xF0!#{o&f0O2S5Bf!#|'-!wS%Cf4!#<~&!|4%!|N%D!{}B@!s+$ES5Ef0Q!$%j$k!$Ik-Q1z!s:&!#V9%fxp+01g!|&'!{rX!#C]&5FQ3bQ2oQ1U!s+$!$Gt$!#Xk6a!~F%GQ2>f0O1O2S5H!~R$i2F1n!vR$FS5I!|VB4^Q4aQ4bQ!#=114dQ!#<K0Q!#<D&!#4n/!{r4!{h$4sO4S5J!{c[z!#7dP!#:^'!#~Q%2S5KO3S5LO3S5M!zW$!#8r+!#:pp6O6S5N!t}BuQ3KQ5K!tQ5!u\F5@Q4;O3Q4OQ!#9~'!|SP!#9k&!|Q&O!x/31@f!#Kn$_f0Q5!|>$nO!|Y%f5Q1Df2!#9p$P!|X&_Q5D!#5~%Q!#9XK!|_'R!$+q&p+01nO2Q1y!|g,!s:$!|b,{p+01jO7!|b-!#9\Y!s+$!#9R/S5SQ2?Q1:Q3eO2S5Tg01fSS5U!#f|,5VO6S5W!}D/g01FRS5X!}L'!$Um-!#OM&!#a0&e!#d&$Q5G!vW%5H!$VY,O!#5%$F!#;&S!w},!#:y7jQ1>Q2fO2S5Y!s:&59!s+$:Q4kO3S5Z!#:u%[!#:u%S5\!sl3!sa+!su&!v@$]!su4!sC%bO2S5^O3Q4lO3S5_O3S5`O3S5a!#;|1O3!#;{2!#<%,4O2S5b!#G,-S5cf!#<M05O2S5df3!sJ,O4S5e!#3jAg01EnS5f!#;SU!#3l:iO2S5gO3S5h!}O&!~9'!~/HKQ!s^'!#Q9+5i!#4GD!#3jB4vQ5h!#I,`!#=yFx!u&+j!sVBxQ3KQ5g!#Hl,k!tf+!wWW!#Hj%!vd'4yO3S5l!wAOl!#6J'!wA-mO7O8S5n!#6TPi2G4__x4!s4$Gi2H4__x5!s4$!t@$!s%/!#37&f0!#IA%!{U$oO2!#@A$!#I8%5oO2S5p!#@\$qO2!#J9%!#IQ$J!{e%rO!$>T+f5O2Q1Df5f6!#>G$s!t7,3!#J--4!sE%tQ1_f5!st&!sY&u!#7{+uQ1JO!#8:%v!#7|3!#8&<G!s+$Hf0!#7o0i!#@?,!#5i&mO2S5!#XJ,9fa!#6$$!#7f$4!#7lRQ5TQ5VO6O@i2I2A!wr%IQ3nQ3tQ40g01K7S5x!wL$RQ1>Q3sO2S5y!s1$j!wr$>g01gd!#dj%d!u&+p!#rU/!#zK$p+01R!#i'_!#7]9g01i>S5z!s1&g!s-%jH!#@['{Q!#6`$n!#KQ3!#6Q'!#BJD!#3EFK!#ULa[!t4BX!#A?:!sw`!#Kv'!#APR!}[-!#T4$f2O3S5|Q1@Q4\Q1Df!#SS%Q1@Q5CQ5P!#@|B!{l/Q5wp+01jf!yU$fO5!{K-!#`v[!z<]!#fo8Q!#f`+!#QXU!#eI-!#dt>!wA-@S5}!#dg+5Bf1O2Q!#dV6S5~f0Q1z!#D?+w!#dYh!va@!#L|:!#c/$!#xB$S6!#FC,g!#c/4i!sL&1!#c2162!#Me7!~u;Q5Z!~Q7S6!#B#,t!~Tf!#=h'!~TC!#_CJ5@!#Kt/S64!#KwW!#Pt/|Q!#^&$5D!#K:KS65f0!#K#/!#]o+0O2S66!yq,afz!#Tk/!#K/k!#8~e!y+3z!s+${!#]:+!#8b;>!y4aX!y4$!#6[&S6!y7,67!x>IQ!#6\-0f1O3Q5|!w|5f0Q61Q4L!#>K$!~CfO<Q3cg01jf!$19768O6Q3nQ3uQ3~Q41Q2bQ2e!$%'+2eO!$${&23O2S69!$$nA2eQ23!$UH&!sX$:!$$n~!$$nN!t]%;!~A+!#zG969!$+hpeQ!$+`'3!$&B$6<!vc:!vZ$6:!$+S%!$+H~!$+HD6;Q3KQ!$+=D6<!$+=jQ4AQ4C!$'a&e!$'a&O2Q!$'Y-!$=L33k!$'O+O!#jH^!vNa4;Q4OQ4!yuD1A!u1$JO!$3gg!uf`5}Q5~f0Q20!vu+ft!#|s~!#|s%!#e>T!#6<&>Q63!#e;7!s1$!wv&f3!#X{&s!#Xq0O4!#>bf!#XH$pO2S6=!#8_'>!#JFZ!#f^S6=O3O3S6?!#fK:!#?JXQ!#>a$|!$s0+Q66!y,,^fw!#>Ty5FQ!#b80!#Ti'!%7G1Q3r!#a|3V!#a|r!#?K5!#at35]O3Q5_O3!#?V&!sX%5\!#`p=!#`Q,5d!z_,RQ1>f6O2S6@f6!ziQ!#[}95i!#7}A?!#`5/!#FiD!{AE!#]bb!#GJ$!#]T'!#\t$!{&VG!s+$Hi2J4__x6!s4$J!xO65XQ5q!#lV+r!#\k$!#\T+f6O3Q!#\105oO2S6AQ5uO2Q!#[ZV!s+$Jf0!|m-!#[jCkO2!}7,9fY!#DB$!|d%4!|pAi2K7__sat1!#9Z$K!}%1!#[r+L2A!sq%LQ3nQ3vQ3}!#D4&g!#D4,gO!$F1-2!$s8,6BO1S6CO2S6D!#DIBgQ6C!#DI%!sX%E!#DI~!#DIN!t]%F!#@zCD!#DIpg!#DI'6C!#DI%G!vc:!vZ$6E!#DI~!#DILF!#DIIG!#DIxg!#DI+g01H>!#DK+!$ZA7!#DM+K!$V&$!sS?O6e!#B2h:!t/+fl!#B2g2!thD!#B6X!#^ElZ!#@ZI!#NM%8O2O3S6H!#@W:!zBAH!#~F1!#_WF!#_T'f1!#8N'28O2S6I!#~%'!$8w%28O2!$BR2!$EM+26!xL,o!xL0!#AOl!#A:%!t5&g01IPO2S6J!td$eQ5!$Pf&3dO2e!#Aw+5IQ5S!sc&3!#3H$UO1S6KO2S6L!sc'!#8P$!#BU56J!#B?/X!#B?o!$Dd&l=S6M!#B5&]!#Z]%!#}P'm!#B@$4p!wW$!#Bm2]Q!#}G+6N!#aC-O!#BT9sO4S6P!#B-Y!{8GuQ4y!#vJ1!z{G!#ks,!#zC|!#}#I5KQ3K!#d-+!t`-!v6W!uV&!v<'5LO3S6Q!tWH!s[%6Q!#z=4!$1cWGQ!#D$11AQ56f0!{H%6If!%87+CQ1Df3!#xq$!#D&+2!~h%6A!#xm'6A!#Tl$2O2!#eTGG!#x^>!#3K&9!#Cc$!#My-!~~;Ki2M!#Cc%!ux%M!#3=/!}}+3d!u[&L!}}0!~[+O>i2N2A!t5%NQ3nQ3wQ3|!#D,&iQ2cQ2jQ2mQ2t!#?RTR!s}$!#ALWi!#^o+l!#AL%R!#AL9!%8m$s!#AL~!#ALK3L!#ALIR!#ALxi!#^o,3bQ1=Q2LQ1=!$r}/fQ1^Q5GO!$rb,`O2S6SO3!%_Y-!%~670O2S6T!%sc%!s3$UO7i2O1!%9q$OQ5x!%FE+aO1!tJ+!tG%!t,=6TQ6UO7!sl%p+01GQ2LfLO6!se,e!se>2M!$sl%2LO2S6VO7!#af+f!s^A6VQ5GQ6Sf0!$f?2bO1O2S6WO1S6!~i%BQ2>Q!s7%YO2S6Z!yz&!#ue$!$p,$S6[Q!#ue'a!#ue4c!$Yn66\!z`<60Q62Q!$cWTQ6XQ!to+6[Q!t1D!#F@7N!v[,fh!#FAg!teA!#yg@!#yA&]!w$,i!w$5k!w$8^!#b3>!~S3!$Pw[5?!#`ZJuO3S6_Q3K!#Fv753!$O?N!$O'-f!$b[$_f0f!z}$`!#FT2!$4y,!#XA$!#F`7A!#Ff+JQ2M!xu-kO4!xu-!#Fjl!zn`AQ!$Pl,l!$Pl5l!#z|+!$dS$!$Plf!$PiJbO2O2S6a!$Pi+6b!w=&012F!{zZ6]Q!{<7Q5OQ!$J80oO!$J84o!v-,|!|C$!$J8x!$J5%6SO2S6cQ!$J0'`O2S6d!#KD7!%rX0!$J%+2M!zl$6a!#@a%b!sM,!#Ka,!y\S!#aN1!#K0'5`!#fV$!#Jp/!$GEC!#eh[_!#eh:5n!#d2Z!uQ3!#cy'6`!#cr&!$A1&4O2S6eQ1Df4f5!#Fz,58Q1_f4Q5rO2S6f!#F}+f!#F}Q!#d/$!#G'2j!|9,!#3h/:p+01f!zO0!#Fu%!s+$Mi2P!#F{%!v#%Pi2Q!s7&!#:@$Qi2R!s7&!se%R!zR06cQ6d!#d&$S2Zi!s<$S!#@C+fLO6Q3lei2T2A!{X%TQ3nQ3xQ3{!#GA&h!#dH,h!#dH/kO1S6gO2S6h!#d;BhQ6g!#d;&!sX$i!#d;~!#d;O!t]$j!#FFCh!#d;ph!#d;+g!#Im%k!vc:!vZ$6i!#d;~!#d;Lj!#ImIk!#Imxh!$%^8!&'X,!#Fv14G!x_$T!$GB$KS!%P9%L3!#:L$1Q1BO4i2U1ipB012U!#dm+CQ!%%_`!#E1+G!tn,!#E1i!$#X|!#8k1!#\u%^Q4o!$8~<!$Z5/!s+/sf5!$z>,!s2/!$zV0!sa55b!sa<5!$%615!#y`+5!#yK0O!$%8a!$W^$!$%8$qO2S6!#w\&S6m!#]ZB!#_0H6lO3Q4v!s7'!t9%6O2!$hf,5O1!#g`$n!tK+o!$&]Z!$hY87O6S6p!#IDI6nO3S6q!#i<:!${/$!#=_Z!#IZ3!s%'6e!%ok'f2!$Wf$_!#]T$S6!$X%$f!$zp,_!#=s'!#J/+5t!$D-6!#zhH@f0Q2=!%n;%oO1Q2E!%n95oO!%qD%!~J+RfVfk!#za/!$+w~!$+w'!#5c,!#E&+6YO!$+}1!&:y,!$+~m!#3F7!$fq%gO2S6sQ5a!$+y0!sM+6s!#id+!$,4=!s+56@f8!#3$,4!#3oM!$,k$7O2!sh0!#3v-3!#3v18!s`08!s`1!$-L~Q!},%!$-LN!#4UC!#3R,!$cO$!}q`Ji2V4__x!#]t$Vi2W4__x8!s4$WQ!yC;!$,x01_!$bw&!#I2&AQ1B!&bT$!~a'3!&c@$_f7f8O2!$ca-6O2Q1Df6f7O!#iO/4!#Uc-!~z&_f6Q1aO2S6t!#If+t!#If$4!#If5!$-{O!s+$V!s+$Wf0!#3B%j!#3B'!#jA:!#3Z1j!#3Z39fMfQp+01eO<!w^$4!#3/9!#J`%!s+$P!#3A0!$/7&Q3mei2X2A!#4#$XQ3nQ3yQ3zg01W<!t3$p!%YZ$oQ3!%UB$f}!#ER_!#Wd0j!#Wd5!#M@+fw!#M3$!#Wdx3d!#WI'!#WF-!$['X!#ZE1!#WF<mO!#WF4m!uh,!ux$i!#WF~Q3pO2S6u!#WF+^O2S6v!#WF0g01ZPS6w!%gF%aO1!vN-!~g%!}A%!},$3d!#sh$Df0Q6LO2O2g01XYp!%fc$g01liS6!%[g$AQ5G!#`;$yQ1Df1Q1_Q5GQ!#}E$zO2S6{O2Q1@Q!sF11JO2S6|!#\J$}g01mPS6~Q6yQ6{!sQ3>f!%DA$=Q1JO1S70O2S7!&+?$n9S72Q6yO1Q2n!#4-&D!sY0D!s=&7!uF$1f0O2O1i2Y1y!sH$Y!sN%S73f1f1!#R/$f1O2Q6zQ71g01n!#5=7_!t20!s19_!sS&!sz$g01o=!s7%g01o`Q1_!t[&4O2i2Z1m!s]$Z!wQ&5GQ5G!#Se%5GO2Q6KQ70g020D!#P_%!t&&!s%$!tO92o!$W-&!{}&!sI'UQ1JQ43O<OBS74O<O6f0O4Q6}!#m\2cO1O2S75O1S7!&T<$BQ2>Q75!s>%7!#mY/!%TL$S78!|',b!#iW4d!#iW679!#3x<!#LP0!%3<&!%-93!#@0&!$&v/m!$&v2^!$&v<^Q!%=667:!#@;9!#>z&!$N:45bO4O4f4!#L3&=!#@L-!#?0D!$%aW!#K3,6BO2S7;!%$9227O2S7<O3O3S7=!$'E/!t&BuQ3K!t0&7=Q4;O3O!$'}~!$'}$7<!tkH7<!%#?1!$'}B5N!s@;6p!s@;!#M{98O6!sX<!unV7;!w[[;Q5h!w[/!t~:9O6O7!s$&!#DCZ!%8J%i2[4__p!sR%[i2\4__p!%%6$\!}V<!#8|%D!#9Q+5Q!#fI&!#f?&!%5>%Xf6Q5Xf7Q5Xf8Q5X!sb%!sF%Q1D!#Ox%Q55O!sW$f9!s-%!#fNM!%9=%!s+$[!s+$\f0!t8+!$K=+=!t?%=Q1~!#EU'!sH$!&co&!sH,24!sH1!$/B'!sH,9O!#i1+!#D/+!t2,!#OP-!#Df1nO!&Bu'!s$'!t6'O!tz4v!sE,p,1S!s@-r!s_-3]!s?,!&0i'!$LM$!&e'$!vq%!#@_/!#@w+f=f;!#@k$!#@/$!#CU_i2]3Hx!#b>$]O3i2^2Hx!yf$^!#:S%!#@I'`O1Q3oQ6KO3eQ6uQ6vO6!%&ih1>Q!%Y\+!#7d+!$_D:!s6'!#87'b!#870!#8;F!#\dhX!#\d2uQ5KO3S7>!#3S'!$E%F4XQ4OQ!s[+!$9dc1C!#OF+1!%MU$_!%D1$O3Q1Af2Q6r!$98K!#N,$k!#ZI:k!|,%fNfR!#J}t9!#Fh'g01]1S7?Q18f0O2S7@!|O$Q7@!#F'%2>f!|H+!&,O/g!&,O9!vV$F!t2,3dQ!s{-!#HK$f2f1fCf1Q!#HB,Q!tS%1O2S7AO2S7B!sY$AQ6zO2S7C!~D%!s<,!#H9$7DQ6~Q7BQ7C!sB,71O2Q72Q7B!#Gm?73!sS$A!#E'%7A!#GK&Q!#Dr,7DQ76Q!#DH'78Q!#CbN!yU0!#CV%NQ!#Bb/!$FGD!#?[W|!#<kY4|!#AHg!%A7I!%5EL!~GF!udP5M!tI+!~ve!#:U$_f0!%Y;$7E!%oR$!#OY%7E!&LM%O!#>Y/!%6<'1A!#3K$Q1Df3Q5pO!$E]K!#:i%!%+2'!|Q%=O2!#T^+!#:q%!#3Ie!s+$]O!#e`&!#:f'!#:P$O;Q!&8{$!&8n+F!s5$g!&ka0!$#]-!s=-!s]$!&bq<a!&_'64G!#6C%aO!&[]:!s@%!&Y=$4GO!#?R,!u<&>f|Q5yQ!%%l$ze!#;,&!#;3%!s@'!&=F$!&2T&!&2G16ei2_3HGR!sw$_i2`3_H!t+%`!#Rp$n20110!s#$12!s/&i2a1!#bp$ai2b3_H!%v7$b!sX=!sS'c3_H!s3%c!sSEd2_!t4%d!sR?2!sR$e2M!#xG$ei2f3Hol!s_$fi2g3Hao!s3$g!sl+0!t@;h4Eout!s4$h!sTEi3Ei!%_u$i!sSEj2Lh!s2$j!uoEk2Lp!s2$k!sREl2Lw!s2$l!vCEm3HIN!sS$mi2n4HOUT!s4$n!u5Eo5Hstr!#Xe$o!tdEp3HP!#3t$p!sSEq3HHD!s3$q!sSEr3HPV!s3$r!sSEs2HW!s2$s!sREt2HS!s2$t!sREu3Hs!wh%u!w<Ev2HC!sR$vi2w2HM!s2$w!w9Ex2Z!zw%x!sRC!s+$S!sxEy2Zs!s2$y!sREz2C!zn%z!sRE{2C!v+%{!vYE|2C!zn%|!vXE}2Ev!sR$}i2~2H!$+q$~i302HRpB0130i312v'!s2$1i321!sU$3!#4o$Ui332s!~+$33i342hd!s2$4i352p!sP%5i361!t^$3!$wI$Zi372m1!s8$7o").
Qed.

Lemma RZ_st_head : forall m1 m w pv hd st i v v',
  RZ m1 m w pv hd st -> 0 <= i < hs -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  RZ m1 (wbytes m (zw (HD + 2 * i)) (Z_to_le_bytes 2 v)) w pv (arr_set hd i v') st.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflSlow6_1p ()) [] "#'Z9p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]S1=Q!s%$g003lg005ES1>Q!s%$g007dS1?f8f7f6f5f4f3O6g00ASS1@g00?ZS1Ag00USS1Bf3O2S1Cg00V1S1Df3g00WhS1Ep,2dsO1O2O2g00bNS1F!t'$1_NS1Gf2g00U6S1Hg00;DS1I!ud$!u\&JQ1IQ16O1S1KO2S1LO2Q1Gf3Q1LO2O3f2Q1?f;f:f9!ts%O6Q!th$AnS1Mg00:<S1Nf;g00C2S1Op,1pO1!sz$3O1g00D;S1Pg00DZS1Q!s8$E9S1RQ1>f:!t}$FLS1S!s5&O7Q1@Q1MQ!sy&G_S1T!sy'JQ1P!s%$Q!u0%UQ!sm%9O2Q!sh%9!sh5HfS1V!sh-!s['8!s[+8!s[&g00ImS1W!s`'K9S1X!s`%p,2zpp,1Sf7!uu'L@S1Y!sQ$!sC$f7O4!s?%MJS1Z!s<,3!s<%N]S1[f<f;f7O3g00P7S1\!vs'O4O2!s$,Q1?f=g00QNS1]f<g00RQS1^g00@6S1_Q!uE'g00=]S1`Q1Jf7O2S1aO2O1g01_nS1bQ1Uf6!x/$;f:g01`kS1c!vB$f7f5O4f8O6f0!vG&=Q!x#3!w-'!vL&<O2S1d!vO&!s3$e!w//>Q!wl0UQ1dQ!sH4!wL7;!wL+;!x%+W!sV&!wB4:!wB$Q!w=%>!w#%:!w=$Q1Z!s7,3!s7$[f?f>!s4%\f=!w@$:!w-3!tk'?!u54!tk$=!tk+=!yn1?!uC4!ue-W!sH&!u54;!u5/?!t|%;!u5+!s7+!u5'@f?!s4%\f>!u7%!u5/Q1?fAQ1]f@Q1^Q!y+-Q!y#%;!sM$1Q!xw%:!xw$?f>Q!xr%=f;f9O4f<!xr-A!u{9?O2S1f!u~&!s3$g!v%/B!v%4fQ!sH+W!sH&!v%4>!v%/B!up%>!v%+!s7+!v%'CfB!s4%\fA!v6$>!v%1!t['C!y{9@!x6+@!y{1C!ti6?!ti/C!tX%?!ti+!s7+!ti'DfC!s4%\fB!tk%!ti,Q1?fEQ1]fD!wj9?!wj0>!wj$CfB!wj&Af?f=O4f@!wj-E!uW9B!uW+B!uW1F!uW6B!uW/F!uF%B!uW+!s7+!uW'GfF!s4%\fE!ud$B!uW/!t7'G!t76C!t7/G!s~%C!t7+!s7+!t7'HfG!s4%\fF!t9%!t7'Q1?fIQ1]fH!vf9C!vf0B!vf$GfF!vf&EfCfAO4fD!vf%!t}$I!t}6E!t}/J!tl%F!t}+!s7+!t}'KfJ!s4%\fI!u2$F!t},!sl'K!s[%G!sl+!s7+!sl'LfK!s4%\fJ!sn%!sl%Q1?fMQ1]fL!ui9G!ui0F!ui$KfJ!ui&IfGfEO4fH!ui%!tZ$M!tI%I!tZ+N!s7%J!tZ+OfN!s4%\fM!tg$J!tZ'!sV$O!sV%K!sV+PfO!s4%\fN!sX%O4!u0%QQ1]fP!u09K!u00J!u0$OfN!u0&MfKfIO4fL!u0%ZfQ!tD%M!tD+SfRfN!tD%Q!tQ$N!tD%!sC$TfSfO!sC%R!sE%O4Q1?fUQ1]fT!t_9O!t_0N!t_$SfR!t_&QfOfMO4fP!t_%[fVfUfQ!t1%U!t>$RO4g00SV!tQ$@Q1AQ!#B>%!#E&+;bS1h!s4$h!#BX-iO1S1jO1!s$,S1kp,2spO2Q1A!s0$Q1HQ!#C%%h!s%1!sk&l!s`'mO1S1nO2S1oO2O2S1p!t`-Bp,1S!s|$Q1_p,1S!ts2Q!tn0!t/%!tm$qO1S1r!tr/!s$&2S1sQ!t9't!t9'DQ1B!#?2'O2S1u!tA%!#?F,`Q1Jg00VMS1v!#F6'S1wO2S1x!sx$S1yO2S1z!u6/!#:;'O2S1{!s{'!#:O'!sd$|!sd&}O2S1~!sd1V!sd+20!sd'!xv0Q!#Gl/!sp%2!sV$2!sp/g00YFS23!su'!sr&!s7'Q1`g00>:!sq&!w+$4O1S2!|X$S25!vQ'26!tn1X!tn,7!tn'!s:&!wq4lO1S28!yJ+29O2S2:!u%&;O2S2<!u%2ZTS2=!|X$!t1%>!u,'!s;'Q1_g00@SS2?g00A3S2@!#Kd$[[S2Ag00]7S2B!v?'!sj$CO1S2Dg00^PS2EQ!sD-S2FO2S2G!ve+HO2S2I!t_/_nS2J!t_-K!yQ$_Q!s;+!#:x$g00a4S2L!t+1MO2S2N!t++OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2W!#3,%pQ2WQ1?fZQ1]fY!~s9T!~s0S!~s$XfW!~s&VfTfRO4fU!~s%!sw%@Q1tQ2VQ1?f^Q1]f]!t$9X!t$0W!t$$\f[!t$&ZfXfVO4fY!t$%!sw%@Q1zQ2UQ1?fbQ1]fa!t$9\!t$0[!t$$`f_!t$&^f\fZO4f]!t$%!sw%@Q1~Q2TQ1?ffQ1]fe!t$9`!t$0_!t$$dfc!t$&bf`f^O4fa!t$%!sw%@Q22Q2SQ1?fjQ1]fi!t$9d!t$0c!t$$hfg!t$&ffdfbO4fe!t$$!sw&@Q26Q2RQ1?fnQ1]fm!t$9h!t$0g!t$$lfk!t$&jfhffO4fi!t$%!sw%@Q2<Q2QQ1?frQ1]fq!t$9l!t$0k!t$$pfo!t$&nflfjO4fm!t$%!sw%@Q2IQ2PQ1?fvQ1]fu!t$9p!t$0o!t$$tfs!t$&rfpfnO4fq!t$%IQ2PfQQ1\fwfvfuft!#=p%FQ1>!#DF%xO2Q1w!#<%%!s>-wO2Q!#6{+!sE4vO2!#5d,!sE+=Q2LfuO1Q2M!sZ0_Q2?Q2@Q1>Q2AfuO1O2O1S2XQ2E!s4%Q2!#A#&AQ1B!s=,1AQ2DQ2!{x%!s$&Q1?f{Q1]fz!vA9u!vA0t!vA$yfx!vA&wfufsO4fv!zI%!uJ-zO2S2Y!v+22Y!u}?y!u}>x!u}Cx!u}'ZQ2E!s4%!u}5x!u}/Z!u}1!tZ1{!wx;2Y!tr<y!trCy!tr'[Q2E!s4%!tr5y!tr/[!wo0p+01@Q1]f~!wr9y!wr0x!wr$}f|!wr&{fyfwO4fz!wr4}O2S2\!uf:\!uf<|!ufC|!uf']Q2E!s4%!uf5|!uf/]!wX=~!y4>}!tXC}!tX'^Q2E!s4%!tX5}!tX/^!w>2DQ1]p+01C!wA9}!wA0|O2O3p+01Bp+01A!wG%!x+$f}f{O4f~!wJ3!sN$!uX=!sE%!u[A!sJ&!u^%_Q2E!s7+!ua4!s@,!ud&_!w<3!tC'B!tCFB!tC'`!t%&B!tC<B!tC/`!w#0H!w#&G!w#8!sc%!w&-!vO&!w,%Fp+01E!w,,Dp!wB'@O4p+01C!w6+!uO'D!uOFE!uO'a!u5&E!uO<E!uO/a!{$4!t%4F!t%'b!sg&F!t%<F!t%/b!vP-L!vP&K!vP<F!vP3E!vP'!sE$I!vP,Hp!ve'D!vP%G!z`/!u54H!u5%!tp&H!u2<I!u2/!si1!sA$O1!vG+!s\-J!s\=J!s\'!uz&P!uz&O!uz<J!uz3I!uz'Np+01M!uz,!y-$!sZ$H!uz%K!uz%!th-L!th=M!th'g01b>!#jX&UO1S2cO1S2dg00d_S2eg00eJS2fQ2d!sL'!s%$2dO1S2gO1S2hO1S2iO1S2jO2S2kQ1DQ24Q1IQ15O1S2lO2S2mg00ebS2ng00fGS2o!tZ$fQ2?Q1Dg00ffS2pQ2dQ24g00gHS2q!sH$4O2S2rQ2jQ2lQ!s:&!sw$sO<S2tg00gbS2u!uS0NO1O2S2vO1!v,'?Q2v!xe%uQ!#Ka$w!sA'DO2S2xg01cZS2y!w'&L!vV%!}L%M!s3'!s>$S2z!s4'G!x:&LO2O2!#r7$!s+%g00hGS2{Q1JQ1nO2S2|!#R[&JO2S2}!sh'nO2!s?'o!si'S2~!s/&3!x='!s\$31g00hoS32g00iKS33!t,%f1O3pB0000i202HapB0120S34Q31Q3!u1+o!tq-!sF$5Q!to&KO2S36Q!td,K!td,L!td+37!s/'8!t#&!tO&K!tO,!tI'9!sH&2z!tA1:Q!w$%S!w$2SO2Q!vu2U!vu6f2Q2qg00iog00jU!v8'O2Q2}eS3;O1S3<Q37f5Q!s3%=Q2~g00k6S3>g00kVS3?O1g005cS3@Q!s3&lBS3AQ1>!s3%`S3B!s3'm>S3Cg00mbS3D!s;'nMS3Eg00nlS3FQ3Fg00oLS3Gg00olS3H!#vY$0WS3I!{$+3Jg011:S3KQ!s<&lO2S3LO4g011aS3MO7g012AQ!t6&Q3GO2S3Ng012cf!up'13US3Og0145S3PO2Q1FQ!s6%Uf0f2O2Q3PO3dg015AQ1>Q1Bf1O3O4S3Qi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q2mf0i247__arith!s<$4i256__sat6!s6$5i26!s6%4!s6$6S3Ri27!s9%2!s9$7i28!s6%3!s6$8!sO%i29!s<%5!s6$9!su':!s<%7!s6$:i2;5cstr0!s5$;i2<4cstr!s4$<O4O2g01TUS3Sp,3memg01dK!um$>g016hS3Tg017D!s9%O2S3UQ2dg01dhg0199S3Vp,1Sp,2spp,1p!#fk%2dsO6g01:P!s_%!y}$BO4S3WO4S3XO3g01f6!sC&3XO3O3flQ1[p+01T!{5$!~v$O3Q1@g01^>S3Y!sB$O1Q1@p,3ROM!s6,g01SMS3Zg01[ZS3!sl$PO1!{j$!sL%3Q1@Q3!s{$Tg01Z3S3\!#a4%kO2S3]Q1kO3Q19g01VcS3^Q1FQ1;!v3%f0O1g01?TS3_Q1:O1S3`O3O1S3aQ!sP++01Vf1O1Q!sB%!||%i2=1x!}p$=!#A1/V!#:c%U!#:c;P!#:c2O!#:c&!v=%!#:c+R!sU$p+01N!#:c$QO6f0Q!vN%V!vN2W!s6$Q3ZQ!vD%S!vD%X!sB%!vD-WQ!v2,Q!u^2Y!u^4!uY1!t>-X!t>2T!t>%!tj$X!t>/X!t>>Z!t>>!vo&Z!vo&Y!vo<T!vo3S!vo'!us%!vo,Vp!w+'R!vo%UO6f0!uJ,Z!uJ2W!uJ%\p+01[!uJ/[!uJ>]!uJ@!t+-X!t+%!uT$\!t+/\!t+>^!t+<!vN&^!vN&]!vN<X!vN3W!vN'!u_%!vN,Zp!vc'V!vN%!#_A$!u8+Z!u8%_!tF$!u8/_!u8>a!u8>!sf'`!sf>b!sf:!uv&b!uv&a!uv<\!uv3[!uv'`!u2%!uv+^p!v3'Z!uv%!#a7$!tr%b!tr>e!tr:g01JYS3bQ!#P:-aO2S3c!s9$!#|{%!u9&e!u9<`O2O2S3d!u</_O2S3eO3S3f!$,hAp+01dO2S3g!#{@$!s6+h!$$+,Q3f!$$c7p+01cO2S3i!sc,!s6$j!sc3V!sc/f0!sU%!v{,bp!w8'^O4S3kO2O7S3l!sj$W!sj'!#y`2!vN%!#yc+Q3f!sB%!s>$4S3m!sA$Z!s>13S3n!s>$!zt$fQ3f!s>&Q!xL%d!u;$Q3k!sm&!#5E$!s$'i2>1zpB012>g00bhS3o!wm0d!wm<_!wm%p!wm/^O2S3qO3S3r!wm=3iQ!vn2r!wS<bO2!wP,b!vd%s!s`1!wP0Q3c!wQ3ap!}|']O4S3t!sk%u!wQ-r!wQ9`O6S3v!wT-r!w<+`O4S3w!wT'!s>/3S3x!wT,eQ3r!s>+y!wW&c!uB$Q3t!sp+zO2S3{O2S3|O2S3}O2S3~O2S40O2g00cCS41Q1UQ2dQ2eQ2f!s2%!#Hy%J!#E>$42Q2nQ!#Ms0Q2p!vl$J!#MU%1JO2S43!#N&$Q2rO<Q!#MV1`O1O2S44O1S45!#MY+44!s>%6Q2wQ2x!#IB%_!#M+$47!#IE+_!#IE4a!#IE5S48Q2|Q30Q34Q35Q36Q38Q39Q!#JF'e!t&&9!t&,e!t&5g!t&8:Q3<Q37Q3=Q2~Q3>Q3?O1Q!#Il%Q!#Ig%Q!#Ib%Q3C!#HH+EQ3F!s%$GQ3HQ1>!#I%%!vV%;Q3KQ3JO4Q3MO7Q3NQ3Q!#Gz$!#Gn$!#Ge%42f!#F4$!#G@$!#Fe$!#G\$7!#G/-!#F}-!#Fs$!#Fj$!#Fb&!xY&!#T'$2jO1S4<!xa%!#Sh%h!#y8$4=O1S4>O2S4?!xq9!x]'Q4<Q4>!xz&!sX%@O<Q45Q!xG+47Q!wa>49Q!v{pJQ!#M+'!t]%A!v{D?!v{iS4BO4g015`S4CQ3TQ3UQ1Ug017dQ!#J:=S4DQ3WO4!sX&2dQ!s7&S4EO2g01;0S4FQ!#ZP$e!#5Y=gQ3hQ3dQ3ep+01W!}=3a!|}%GO1S4H!}=-!s7$IO2S4J!}@0`!|<&K!|<,`!|<5b!|<8L!}@Bf!t&&M!t&,f!t&5h!sL&N!t,3O!}Ct!vj%O2S4Pg01<@S4QQ4P!yPC1A!wL,!sh'!yb7S4R!yeSS4SQ4HQ!wZ+4KQ!vt>4MQ!v31p-0!uT$!v91g01<gS4TQ1>f!uc$U!vC'g01=ES4V!vH7g01=iS4W!vd9!v{FBO2S4XQ3Kg01>MS4Y!s<$3O2S4Z!w%&g01?0S4[!ss7f3O6S4\O7Q3_Q3F!x@C4XQ4QQ!t$+S4]O8!x0;i2?4__x1pB012?i2@4__p!s4%@!va&1!$3/%f0O2f!#d/%1B!v]%^!#F%,?!s+$@f0Q1y!}[+f|O3!x}5!xzS!xwB!#_^%IQ17O1S4_O2S4`!#_f+4_!#_f+HQ1J!s7$S4a!#_q'4b!s/'c!#_q/4_!#_q34d!#a</!sk,!#_y%4e!~K6!}}'f!~K,h!~K5j!#3O7g!{;,4bf8!#_o$4h!{H,!#Z>&@6S4iQ3?g01@VS4jg01ABS4k!sD%AkS4l!sR$UO2S4mQ!s?$Q!s:&!$TS%2S4n!s9'QO2S4oO3S4pO3S4qg01BTS4rO2!|b'O3S4s!|g-C@S4t!s{$!|m$2O2S4uf1Q!s;&!sA-!{_$vf3!#4W&O4S4w!s5/O4!#4j'!}H9!{gB!|n%2!#5%'xg01C^S4yg01DES4z!sL$;!sO&4=O2O3S4{!#5D'!|t&!tJ:!~g:!}r:5O6S4|!u#@g01DhS4}!t[$ZQ4{O3Q4Qg01EKS4~!tz&11Q1m!w<$50!tw&!~oL!t$+!uo%PQ4xO3O3S51Q4QQ!t1,8O3S52!#3>&53O8!#3@<!#38&A4__x2!s4$Ai2B4__x!sB%B!#3L0!s%%FQ1>f!#{}&2O2S54O3Q1@f4!{r$_!sB+3O2S55O2S56!$<s&5!$<Y%f2!sJ$!#9f$f3!sB%8!}B1!#4C0A!s+$B!#4O+u!$$}+!#M,'22O2!#4f+fp+01@O!#4G$4i2C!#dx$!#4]$C!#4{WCi2D!sl%!sB%D!s+$!#59H!#;2B!w+,!~c$Q4j!~@'!~I&g01FlS59!s1%GUQ!#HP&5:Q4nO3Q!~K$5;O3Q!~C25<!#??'!}{&uf1!}q-5=!}cC!|?;]!|B;4O6S5>!}@\!#;dFx!~K'4|!#<FQ!|[2;!|[+?!}M'!|DD!|<%!|-%i2E4__p!|P%ES5@!x<0!#{b&f0O2S5Af!#{v-!|N%Bf4!#=&&!|&%!|D%C!{sB@!s+$ES5Df0Q!$%i$k!$G{-Q21!s:&!#Ua%ftp+01g!{x'!{hX!#Ca&5EQ3bQ2oQ1U!s+$!$Gg$!#X^6a!~<%FQ2?f0O1O2S5G!~H$i2F1n!vR$FS5H!|LB4`Q4cQ4dQ!#=514fQ!#<O0Q!#<H&!#4d/!{h94vO4S5I!{c[|!#7ZP!#:K&!$PZ&2S5JO3S5KO3S5LQ4QQ!#8e6!#:`g6O6S5M!t}BxQ3KQ5J!#:8W5?Q4;O3!u;$2!|SW!#9a&!|Q&N!x/31@f!#Kr$_f0Q5!|>$oO!|Y%f5Q1Df2!#9f$O!|X&_Q5CQ1JO2!#9KK!|\'P!$+a&p+01nO2Q20!|d,!s:$!|_,wp+01jO7!|_-!#9OY!s+$!#9E/S5QQ2@Q1:Q3eO2S5Rg01fSS5S!#fy,5TO6S5U!}A/g01FRS5V!}I'!$U]-!#ON&!#a|&e!#cr$Q5F!vT%5G!$VI,O!#4~$F!#:uS!wz,!s%'!#:o2lQ1>Q2gO2S5W!s:&59!s+$:Q4mO3S5X!#:k%Y!#:k%S5Z!sl3!sa+!su&dO2S5[!su4!sC%cO2S5\O3Q4nO3S5]O3S5^O3S5_!#;r1O3!#3/2!#Ft,4O2S5`f2!s;06O2S5af6!#<>-bO4!#G]+!sL$5O2S5c!#GW/5d!#GKCg01EnS5e!#;jU!#4':jO2S5fO3S5gO3S5h!}i$!#`K+!~IFJ!sz4iO2S5i!v[$!#Qm/5j!#4wD!#4BB4yQ5g!#IM`!#>QF!u?%!xO$k!u5+l!saA5kQ3KQ5i!#60'S5m!tq+!w{W!#IC%!w,45kO3S5!zx$o!wpOo!#7;'!wZ-pO7O8S5q!#7EPi2G4__x4!s4$Gi2H4__x5!s4$Hi2I4__x6!s4$!#X}$!s%1!#4<&f0!#J9%!{t$rO2!#AC$!#J0,J!|r%sO2S5t!#Ah$uO2S5v!#K>%!sL'!}'$!$Pi&AQ1Bf5O2Q1Df5f6!#?V$x!tD,3!#K3-!$aN$5yQ1_f5Q5wO2S5z!#9'+zQ1JO!#9B%{!#9/3!#95<G!s+$H!s+$If0!#Kc-!#92-i!#AW,!#7+&m!#K{-9fa!#7@$!#8r$4!#8~@i2J7__sat1!#`@$J!#97-Q5RQ5TO6O@i2K2A!xI%KQ3oQ3sQ40Q41Q2c!#pJ+!s2$!#Y]%I!$ig,5|!#pW$5}!#jd9cQ5|!#j[%5|O2!#pT-!#ja~!#ja@I!t]+!#n[G5}!#n[i4BO4Q!#jY'2c!#j#&Q4EO2Q!#iz-!#x$03iQ3j!#ip+!#dg_!vYa4;Q4QQ4;!vQC1A!u1$JO!#r6g!#gOtQ!#g@+!#R4U!#f%-!#eT>!#6$,@S5!#``'@Q5Af1O2Q!#e66S60f0Q1}!xr+fx!#e9~!#e9%!#MXTQ!#CG:5XQ4p!#Ve461!#Ar7!z<&f2Q4wO4!#Vw-!#aY`!#>Z$f!#>Z`!#O'B!#AW%!#`>R5?!#Ly/S62!#L|W!#__5f2O3S63Q!#_1$5C!#LNKS64f0Q1{!#^v61O2!zK,bf{!#Uy/!#L@kQ5EQ!#Ks0!#=:'!#5e,`Q1JQ3g!#K_3T!#K_{!#Jz=!#Jf'5[O3Q5]!#Fb$!#JPF5`f2!#Ic,65!#J/'5cf3Q5b!#jBF!#IpoqO2S66!#Ht&!#Ij+!#Hti66!}@J!#GKb!|i%!#G/'!#FO$!|mVG!#F<$!#F4<!#EK'f6O3Q!#E$05sO2S67Q5zO2Q!#DX~!#DX-lO2S68!}`,9f]!#D[M!s+$!#DP;L2A!#9z$LQ3oQ3uQ3~g01K7S6!{i$!tR$Q3tO2S6:!s1$l!vW$>g01gd!#@d%d!u&+p!$8o/^p!$F1&N!#DA_1!#:-8g01i>S6;!s1&g!s-%jH!#_M&6<Q!#UR$!#:R4!}q+!#a<D!#:'FJ!#:'a]!t4BZ!#`1:!sw`!#jh'!#`BR!wW,63Q1@Q4^Q1Df!#r/%Q1@Q5BQ5O!#:=Bf!#_F,Q68p+01jfZp+01fO5!{?-!#AM[!z0^5~Q60f0Q21!#a'+s!#C3h!td@!#C3:!$#t$!$=5$S6=!#c/+g!$#t4i!sL&>!$#w16?!#CtA!#CN94v!#:p-!#CNrk!#CN~!#;\,5nO3S6@!#C\:!#C/XQ64f0!#gO/!#7[+oO2!yR,]fv!#B:y!#6Vd!#A:16;!s+$<!#yR+!#6:;=!xoaZQ4y!#43+S6A!wT,A!wRI!zz'FQ1>f0f1O3Q63!#3v4f0Q6>Q4!#T0$!}|gO<Q3cg01jf!$M'76BO6Q3oQ3vQ3}Q41Q2dQ2h!$EW+2hO!$EO-2!#Yl+O1S6CO2S6D!$EQA2hQ6C!#Yt%!sX%E!$EQ~!$EQN!t]%F!#VFB6D!$INphQ!$IF&6C!$F}$6G!vc:!vZ$6E!$I6%!$I'~!$I'D6FQ3KQ!$HxD6G!vMi!#]=$4E!#]@&h!#]@&O2g01H>!#]?+!$YE7!#]A+K!$UE$!sS?O6e!#]f_!#<t';!t/+fl!#<tg27e!#Y,w!#\zl\!#:vI!$u[%9O2O3S6H!#W\W!s]&!#}W+!#^4F!#^1'f1!#lT'29O2S6I!#}:'!$7~%29!#|~2!#^R'f0Q27!xL,o!xL0!#;ll1!%Ng/g01IPO2S6J!td$eQ5E!#Ax%3dO2e!#WP+5HQ5Q!sc&3dQ2?!%'_$6KO2S6L!sc'!#Mc$!#X-56J!#Wp/X!#Wpo!$Cy&l=S6M!#W]&[!#=L%!#|a'o!#Wh$4r!wW$!#X=2[Q!#|X+6N!#`a-O!#X,3!#Wp$vO4S6P!#Wf}xQ5n!#tj1!z{G!#L:,!#x||!#{vI5JQ3K!#FX+!t`-!v6W!uV&!v<+KO3S6Q!tWH!s[%6Q!#x]4!$0tWGQ!z>/!{I%56f0O2S6R!{V$If!%7>+CQ1Df3!#vv$!#Y8+2!~k%67!#vy'67!#mc$2O2!#cWGGf0!#Y$<!#3N&9!#Cq$!#HA-!#3%:Ji2M!#vK%!u{%M!#3@/!~$+3d!u%%6L!~$0!~^+O>i2N2A!t5%NQ3oQ3wQ3|!#D,&jQ2eQ2kQ2mQ2t!#?UT!$Y;S!#AO+j!#AO'2l!#AO%S!#AO9!%8%$s!#AO~!#AOK3L!#AOIS!#AOxj!#AO+Q3bQ1=Q2MQ1=!$r+/fQ1^Q5FO!$qi,`O2S6TO3!%^`-!%}@7!|E$U!%rm%!s3$VO7i2O1!%9,$OQ69!%EL+aO1!tJ+!tG%!t,=6UQ6VO7!sl%p+01GQ2MfLO6!se,e!se>2N!$rP%2MO2S6WO7!#z]+f!s^A6WQ5FQ6Tf0!$eW2b!#_w$XO1S6Y!#<Z%2?Q!s7%ZO2S6[!yz&!#X8$!$oK$S6\!#X8+a!#X84c!$Y-66]!z`<6=Q6?Q!$boTQ6YQ!to+6\Q!t1D!#FC7O!v[,fh!#FDg!teA!#\:@!#[l&^!w$,i!w$5k!w$8_!#\7>!~S3!$P3[5>!#G%I4xO3S6`Q3K!#Fy753!$NSN!$N?-f!$/<$_f0f!z}$a!#FW2!$2~,!$AH$!#Fc7A!#Fi+KQ2N!xu-kO4!xu-!#Fml!zn`@Q!$P$,l!$P$5l!#]n+up+01h!$P$f!$O}JbO2O2S6b!$O}+6c!w=&012F!{zZ6^Q!{<7Q5NQ!$IO0o!$IO5o!v-,x!|C$!$IOx!$IL%6TO2S6dQ!$IG'`O2S6e!#KG7!%q_0!$I@+2N!zl$6b!#@a%c!sM,!#Kd,!y\S!#DL-!#b6-5^!#ax$!#Js:!$FOE!#G`:5j!#GcA`!#I-/!~t/q!#y/Z!u^35VQ5u!ve$a!~d&!$?C'4O2S6fQ1Df4f5!#G/,58Q1_f4Q5rO2S6g!#G2+g!#G2Q!s+$H!#G82j!|F,!#3u/:p+01f!z\0!#xl-Mi2P!#G0%!v#%Pi2Q!s7&!#:M$Qi2R!s7&!se%R!z_06dQ6e!#yM$S2Zi!s<$S!#@P+fLO6Q3mei2T2A!{e%TQ3oQ3xQ3{!#GN&i!#dU,i!#dU/lO1S6hO2S6i!#dKBiQ6h!#dK&!sX$j!#dK~!#dKO!t]$k!#FSCi!#dKpi!#dK+h!#Iz%l!vc:!vZ$6j!#dK~!#dKLk!#IzIl!#Izxi!#Iz,!$Bb,!&&l,!#G'14!xS$3T!$#q$KS!%OZ%L3!#:Y$1Q1BO4i2U1ipB012U!#d}+CQ!%%+`!#E>+H!tn,!#E>i!$>_|!#8x1!#],%\Q4q!#s}<!#z:/!#zF05!#zF,!s2/!#z^0!sa55`!sa<5!$?t15!$74+!sM-!s$%!#ue`!$VO-rO2S6m!{]&S6n!$6f`!#\&&6mO3Q4y!s7'!t9%6O2!$h/,5O1!#gp$!$5~&S6p!#}1Z!$gz87O6S6q!#IQI6oO3S6r!#iL:!$zF$!$7h_@!zN66f!%o#'f2!$Ux$_!#]a$S6s!$zS$!$z/,_!#=s'!#J<+5y!$B>6!$8'H@f0Q2>!%mO%oO1Q2F!%mM5oO!%pX%!~J+RfVfk!$7y/!$B`~!$B`'!#5c,!#E7+6ZO!$Bf1!&:5,!$Bgm!#3F7!$f:%hO2S6tQ5_!#3Q&!$$w2t!#it+!$BuC!#34/af8!#3$,4!#3oM!$fS$7O2!sh0!#3v-3!#3v18!s`08!s`1!#3}H!#GbZr!#Gb:!t6:!#4UD!#3R,!$b#$!$B[`i2V4__x!#^%$Vi2W4__x8!s4$WQ!yC;!#H}'!$b6$_!$a1&!#I2&AQ1B!&ak$!~a'3!&bW$_f7f8O2!$as-6O2Q1Df6f7O!#i\/4!#Up-!~z&_f6Q1aO2S6u!#If+u!#If$4!#If5!#39NI!s+$V!s+$Wf0!#3B%j!#3B'!#jN:!#3Z1j!#3Z39fMfQp+01eO<!w^$4!#3/9!#J`%!s+$P!#3A0!$DZ&Q3nei2X2A!#4#$XQ3oQ3yQ3zg01W<!t3$p+01dQ3pQ3qp+01`f}!$<t`!#Wq/j!#Wq5!#M@+fs!#M3$!#Wqx3d!#WV'!#WS-!$=cX!#ZR1!#WS<m!#WS5m!uh,v!x|$!#WS~Q3qO2S6v!#WS+^O2S6w!#WS0g01ZPS6x!%fg%aO1!vN-!~g%!}A%!},$3df0!},%0Q6LO2O2g01XYp!%f+$g01liS6y!sS&5F!#`H$zQ1Df1Q1_Q5FQ!#}U${O2S6|!#T\$!sF11JO2S6}!#\W$~g01mPS70Q6zQ6|!sQ3>f!%Cf$=Q1JO1S71O2S7!tb%n9S73Q6zO1Q2n!#4-&D!sY0D!s=&73!$G#$0O2O1i2Y1y!sH$Y!sN%S74f1f1!#R/$f1O2Q6{Q7!t1$!#5=7_!t20!s19_!sS&!sz$g01o=!s7%g01o`Q1_!t[&4O2i2Z1m!s]$Z!wQ&5!s%$!$l$%FO2Q6KQ71g020D!#P_%!t&&?Q2?!tO:2o!&+q&!{}&!sI'UQ1JQ43O<OBS75O<O6f0O4Q6~!#mi2cO!w2$6O1S7!%^0%Q2?Q76!s>%8!#mf/!%Sq$S7!%]U,b!#id4d!#id67:!#3x<!#LP0!%2]&!s%+!w]0!#?d$!$'1/o!$'12\!$'1<\Q!%<P67;!#@>@v!#@+/1!#?B14Q5`O4O4f4!s?44u!#?@F!$&%W!#KC-lO2S7<!$\a228O2S7=O3O3S7>!$'e/!t&BxQ3K!t0&7>Q4;O3O!$+E~!$+E$7=!tkH7=!tk$!uo%5O2S7?O!$+PJ5M!s@;6q!s@;!#N>98O6!sXR9!sX>!vSV7<!x@[!y?-7?O3!xK/!u1::O6O7!s$+!#EEZ!%8m%i2[4__p!sR%[i2\4__p!%$h$\i2]4__p!%$h$]!~f?1@Q6R!#:]$1_Q56!&5O%!#:#%!#gS%!%Ka$7@Q5Vf6Q5Vf7Q5Vf8Q5Vf9Q5!&[q$Af3!%%>$Df!$/w$O2f:O!%sP'!#DqK!%9x%!s+$[!s+$\!s+$]f0!t9+!&c~'!&{r$Df=Q2!#iG+!#G5$X!sH4:O!#j++!#E&+!sF+!#PK/!#Ea1nO!&C+'O!#js/T!t431|!sE/O!sE4x!sE,p,1S!s@-s!s_-3]!s?,!&1J'!$Mr$7!&d7$!vr$!#Aw$!$T[+!#B%&=f;!#B'$!#A5$!#Dm_i2^3Hx!#cV$^O3i2_2Hx!yn$_!#;k%!#Aa'`O1Q3pQ6KO3eQ6vQ6wO6!$dXh1>Q!%ZA+!#9D&u!#9833!#9/4!#S%$`!#9o-!#Q]H!#]|hZ!#]|2xQ5JO3S7!#gk+!$FQF4ZQ4QQ!s[+!$;4c1C!#P^+1!%N6$_!%Dj$O3Q1Af2Q6s!$:]K!#OE$k!#[a:k!|J%fNfR!#L=t9!#H$'g01]1S7BQ18f0O2S7C!|O$Q7C!#GC%2?f!|H+!&-0/g!&-09!vV$F!t2,3dQ!s{-!#Ic$f2f1fCf1Q!#IZ,Q!tS%1O2S7DO2S7E!sY$DQ6{O2S7F!~D%!s<,!#IQ$7GQ70Q7EQ7F!sB,72O2Q73Q7E!#I,?74!sS$D!#FC%7D!#Hc&Q!#F2,7GQ77Q!#E`'79Q!#DzN!yU0!#Dk%NQ!#Cw/!$GoD!#=6V!$ck$!#=6U6@!#BPg!%A5I!$o4L!~GF!udP5L!tI+!~ve!#:U$_f0!%Yt$7H!%p7$!#Pq%7H!#>]+7!&x8%!#3=$Q1Df3Q5tO!$FtK!#:[2!|C%=O!$h5,!#:c%!#3;e!s+$^O!#fj&!#:X'!#:B$O;Q!&9N$!&9A+F!s5$g!&l#13i!&gD7!$%#-!s=,!$@{-!&_I34I!#65%aO!&[{:!s@%!&Y[$4I!#?_&!#>8%B012>f|Q6:Q!$eu$ze!#:w&!#:}%!s@'!&=q$!&31&!&2|16ei2`3HGR!sw$`i2a3_H!t+%a!#Sz$n20110!s#$12!s/&i2b1!#cz$bi2c3_H!%vf$c!sX=!sS'd3_H!s3%d!sSEe2_!t4%e!sR?2!sR$f2M!y7%fi2g3Ho!$}m$gi2h3Hao!s3$h!sl+0!t@;i4Eout!s4$i!sTEj3Ei!%`H$j!sSEk2Lh!s2$k!uoEl2Lp!s2$l!sREm2Lw!s2$m!vCEn3HIN!sS$ni2o4HOUT!s4$o!u5Ep5Hstr!#Yo$p!tdEq3HP!#3f$q!sSEr3HHD!s3$r!sSEs3HPV!s3$s!sSEt2HW!s2$t!sREu2HS!s2$u!sREv3Hs!wh%v!w<Ew2HC!sR$wi2x2HM!s2$x!w9Ey2Z!zw%y!sRC!s+$S!sxEz2Zs!s2$z!sRE{2C!zn%{!sRE|2C!v+%|!vYE}2C!zn%}!vXE~2Ev!sR$~i302HipB0130i312HR!s2$1i322v'!s2$2i331!sU$3!#;2$Ui342s!~+$34i352hd!s2$5i362p!sP%6i371!t^$3!#qm$Zi382m1!s8$8o").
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
  ltac2:(KReplay.run1z (kr_t_DeflSlow6_1p ()) [] "#'&Bp%1p%2p%3p%4p%5p%6p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1S18g002;Q10Q11Q!sG%S19O1S1:pB1!t7$;Q1;g002]S1<Q!s%$g003lS1=Q1=g005ES1>g00fGS1?Q!s1$7dS1@f9f8f7f6f5f4O6g00ImS1Ag00:<S1Bg00QNS1Cf9g00RQS1Dg00@6S1Eg00K9S1Fp,1pO1f3O2O1g01_nS1Gf2f1O2O3Q!sE'p,2zpp,1S!t2&bNS1H!tq%a4S1If5O1Q1If6O1O3Q1Hg005cS1JQ1>O1g00[[S1Kf6O1Q1Kf7!sK&Q1>Q!tV$@SS1Lg00A3S1M!s<$!sK%!t`$0^PS1N!s6%Q1EQ1LQ!sK'g00]7S1Op,2ds!w;$2S1PO1S1QQ1NQ!s?-S1RO2S1SO3g00?ZS1Tg00USS1UQ1Nf8!t&%TQ1Uf8O2S1V!s3$Ef9Q1L!sD%g00;DS1W!xi2;bS1XQ1XQ!xo'YO1S1Z!xo%O1S1[O2f7Q1@fAf@f?f>f=f<!v`$ASS1\g00AnS1]Q1BfAg00C2S1^!w8%Q1W!s{$g00D;S1_g00DZS1`!s8$E9S1aQ1>f@!th$FLS1b!s5&O7Q1\Q!sy,G_S1c!sy-2!ty+dQ1_!s%$`!s6%eQ!sz%?O2Q!su%?!su5HfS1f!su'dQ!s[+>!s[+>!s[+A!s[$!yZ6=O6Q!us$L@S1g!sL$!sC$f=O4!s?%MJS1h!s<,3!s<%N]S1ifBfAf=!x7$P7S1j!vv'O4O2!s$,Q1@fCQ1CfBQ1D!yM$!{O'<O2O1Q1Gf;f:O2O3!w`&=O6f0!u_&CQ!wL3!vF'!ud&BO2S1k!ug&!s3$l!vG/DQ!w9,!vB%kQ!sH4!vd7A!vd+A!vd1D!vd6@!vd$Q!v_%D!vI%@!v_$Q1h!s7,3!s7$ifEfD!s4%jfC!vb$@!vP3!tk'E!u54!tk$C!tk+C!y-1E!uC4!ue-A!sH&!u54A!u5/E!t|%A!u5+!s7+!u5'FfE!s4%jfD!u7%!u5/Q1@fGQ1CfF!x]3@!x]'?!zX$3!u~$CfA!x]-G!uf9EO2S1m!ui&!s3$n!ul/H!ul4mQ!sH+A!sH&!ul4D!ul/H!u[%D!ul+!s7+!ul'IfH!s4%jfG!uy$D!ul1!t['I!yf9F!wy+F!yf1I!ti6E!ti/I!tX%E!ti+!s7+!ti'JfI!s4%jfH!tk%!ti,Q1@fKQ1CfJ!wU3D!wU'CfB!wU$I!sd$E!wU-K!uB9H!uB+H!uB1L!uB6H!uB/L!u1%H!uB+!s7+!uB'MfL!s4%jfK!uO$H!uB/!t7'M!t76I!t7/M!s~%I!t7+!s7+!t7'NfM!s4%jfL!t9%!t7'Q1@fOQ1CfN!vQ3H!vQ'G!x4$3!t|$KfI!vQ%!th$O!th6K!th/P!tW%L!th+!s7+!th'QfP!s4%jfO!tu$L!th,!sl'Q!s[%M!sl+!s7+!sl'RfQ!s4%jfP!sn%!sl%Q1@fSQ1CfR!uT3L!uT'KfJ!uT$Q!s`$M!uT%!tE$S!t4%O!tE+T!s7%P!tE+UfT!s4%jfS!tR$P!tE'!sV$U!sV%Q!sV+VfU!s4%jfT!sX%O4!ts%WQ1CfV!ts3P!ts'OfN!ts$U!s^$Q!ts%hfW!t/%S!t/+YfXfT!t/%W!t<$T!t/%!sC$ZfYfU!sC%X!sE%O4Q1@f[Q1CfZ!tJ3T!tJ'SfR!tJ$Y!s\$U!tJ%if\f[fW!st%[!t%$XO4g00SV!t<$\Q1TQ!#@E0Q1X!s+-!#>K%o!#@A&!#@G&pp,2spO2Q1T!s0$g00U6S1q!}J$WQ!#A+%XQ!#A$$r!s[%sO1S1tO2S1uO2O2S1v!tS-Up,1S!sw$Q1Ep,1S!tf@!t'%oO1S1w!tj1!s$&2S1xQ!t6'y!t6%g00V1S1zQ1U!#=Y'O2S1{!tC%!s:+g00=]S1|Q1dg00VMS1}!#DY&2S1~O2S20!t&$S21O2S22!u=/!#8|'O2S23!t$'!#98'!sd$4!sd&5O2S26!sd1f!sd,7!sd'!#5G'!ta&WhS28!ta+O2S29!sx&:O2S2;!sx/g00YFS2<!s}'!sz&!s7'Q1|g00>:!st&!w;$4O1S2=!t#%>!vc'2?!tv1F!tv,@!tv'!s:&Q1[O2!t_&AO2S2B!t_2ZTS2C!{{$!sg%D!tc'!s;'Q!xy%!sh$EO2S2F!se/_nS2G!se-HQ1z!se$!s;'!#8b$Q1I!#I[/2IO2S2J!t#+KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2S!}Q&vQ2SQ1@f`Q1Cf_!}?3Y!}?'XfW!}?$^f]f\fZ!}?%!sb%\Q1yQ2RQ1@fdQ1Cfc!sk3]!sk'\f[!sk$bfaf`f^!sk%!sb%\Q22Q2QQ1@fhQ1Cfg!sk3a!sk'`f_!sk$ffefdfb!sk$!sb&\Q26Q2PQ1@flQ1Cfk!sk3e!sk'dfc!sk$jfifhff!sk%!sb%\Q2;Q2OQ1@fpQ1Cfo!sk3i!sk'hfg!sk$nfmflfj!sk%!sb%\Q2?Q2NQ1@ftQ1Cfs!sk3m!sk'lfk!sk$rfqfpfn!sk%!sb%\Q2BQ2MQ1@fxQ1Cfw!sk3q!sk'pfo!sk$vfuftfr!sk%!sb%\Q2FQ2LQ1@f|Q1Cf{!sk3u!sk'tfs!sk$zfyfxfv!sk%FQ2LfQQ1jf}f|f{fz!#:/%!#R#$aQ1>f~O2Q1~!#8U%!s>-}O2Q!#3j+!sE4|O2Q!~N,!sE+<Q1If{O1Q2I!sZ0!#Rc/f{!#S0$S2TQ1N!s4%Q1!#:%&!~%%!s=+TQ1QQ2TO!#In/@p+01BQ1Cp+01A!v23z!v2'yfxO2O3p+01@f~f}f{!zs%!u>,!sf$O2S2U!u{22U!ut>!sw$!uw>~!uwC~!uw'VQ1N!s4%!uw5~!uw/V!uw1!t]4B!wu;2U!tu;!u<%!txA!sJ&!t{%WQ1N!s7+!t~4!s@-!u%%W!wx4F!wx&E!wx3~!wx'}f|!wx'Dp+0!sU%B!t%%!x%6DO2S2X!uo:X!uo?C!uoFC!uo'Y!uU&C!uo<C!uo/Y!wp@E!yO=!uI%!tgED!tg'Z!tM&D!tg<D!tg/Z!wV2J!wV&I!wV2!uH%!wY%!wG+A!w_'Hp+0!s>%F!t0%!w_6G!u[AG!u[FG!u['[!uA&G!u[<G!u[/[!wB3!tC'H!tCFH!tC'\!t%&H!tC<H!tC/\!vv0N!vv&M!vv6G!vv-!v^$E!vv'Lp+0!tT%J!t-%!vv'!u7'J!u7FK!u7']!tu&K!u7<K!u7/]!zn4!t%4L!t%'^!sg&L!t%<L!t%/^!v8-R!v8&Q!v86K!v8-!ux$I!v8'Pp+01Op+0!t+'!z0-!tu4N!tu%!tX&N!tr<O!tr-!si2!sA$!s&$2!s\3P!s\=P!s\'!ub&V!ub&U!ub6O!ub-!s~$M!ub'Tp+01Sp+01R!s{%!ub$!tP-R!tP=S!tP'g01b>!#d[&!s%%eO1S2_O1S2`O1S2aO1S2bg00d_S2cg00eJS2dQ2b!sV&2bO1S2!s[$fO2S2gQ1z!#Ll&!#gb'2hO1S2i!s>$5O1S2jO2S2kg00ebS2lQ1?Q1>Q2d!tv$zg00ffS2mQ2bQ2ig00gHS2n!sH$iO2S2oQ2fQ2jQ!s:&!sr$pO<S2qg00gbS2rp+01QO1!v,'L!s6&O2Q2r!v#0UO1O2S2sO1S2t!sU+Q2!#ME$2uQ2tQ2u!s\$PO1S2v!sJ'QO2S2wg00hGS2xQ1dQ1tO2S2yQ!#Na%dO2S2z!sU'tO2!s?'uO2!#o~%2{!s/'|!sN'!s\$}g00hoS2~g00iKS30!t,%f1O3pB0000i202HapB0120S31Q2}Q2~!si'!t-+pB1!sF$2f1Q2ng00iog00jU!t7'O2Q2zeS33O1S34Q2{g00k6S35g00kVS36O1Q1JQ36O1g00lBS37!#oZ&l`S38!s3'm>S39g00mbS3:!s;'nMS3;g00nlS3<Q3<g00oLS3=g00olS3>Q1>g010WS3?!xG+3@g011:S3AQ!s<&jO2S3BO4g011aS3CO7g012AQ!t6&Q3=O2S3Dg012cf0f2!u^$13US3Eg0145S3FO2Q1HQ!s6%Uf0f2O2Q3FO3dg015A!xx$Uf1O3O4S3Gi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q2kf0i247__arith!s<$4i256__sat4!s6$5i26!s6%3!s6$6!s<'75cstr2!s5$7S3Hi28!s8$1!s8$8i29!s5$0!s5$9i2:4cstr!s4$:O4!}r$TUS3Ip,3memg01dK!uE$>g016hS3Jg017D!s9%O2S3KQ2bg01dhg0199S3Lp,1Sp,2spp,1p!#_D%2dsO6g01:P!s_%!yC$UO4S3MO4S3NO3g01f6!sC&3NO3O3flQ1ip+01Zp+01Y!|f%3Q1\g01^>S3O!sB$O1Q1\p,3ROM!s6,g01SMS3Pg01[ZS3Qp+01V!#5P$[!sL%3Q1\Q3I!s3$g01Z3S3R!u'$Q1pO2S3SQ1pO3Q18g01VcS3TQ1HQ1:!v3%f0O1g01?TS3UQ19O1S3VO!{V$WQ!sP++01\f1O1Q!sB%!|K%i2;1x!|P$;!#=H/\!#7R%[!#7R5U!#7R,!#7D$!#7R&!v7,X!uX%6f0Q!v6%\!v62]!s6$Q3PQ!v+%Y!t&%^!sB%!v+-]Q!ur,Q!uF2_!uF4!uA1!t>-^!t>2Z!t>%_!sB%!t>-^!t>>`!t>>!vW&`!vW&_!vW6Y!vW-!v?$W!vW'!um%p+01\!tk%6f0!u2,`!u22]!su%bp+01a!u2/a!u2>c!u2@!t+-^!t+%c!t1$!t+/b!t+>d!t+<!v6&d!v6&c!v66]!v6-!uv$[!v6'!uY%p+01`!ti%!yg$!tx'`!se%e!t-$!tx/e!tx>g!tx>!sf'f!sf>h!sf:!u^&h!u^&g!u^6a!u^-!uF$_!u^'f!u>,p!w=$!u^$!tZ$h!tZ>k!tZ:g00bhS3X!#qE$!t`&j!t`6dO2S3Y!tc+!xb&2S3ZO3S3[!#|3Ap+01iO2S3\!#r5$!s6+]!#vd,Q3[!#wC7!uR$O2S3^!sc,!s6$_O7S3`!sf1f!sf9gO2!sc,gO2O7S3a!s`$A!s`'!uc'!#pc&!w/$O6S3b!sN$g!sN%!sE%!sA$4S3c!sA$h!s>13S3d!s>$i!w@$Q3[!s>+eQ1j!ur$!u:$!tZ$!sr+fO2S3gO2S3!uS$!v=$jO2S3kO2g00cCS3lQ1eQ2bQ2cQ2!uV$2b!#A}%d!#>o%mQ!#Dk3Q2m!v%$d!#DM%1dO2!#Dw$Q2oO<Q!#DK$cO!#DK0cO1O2S3n!#DN2g!s>%oO1S3p!#DN+!s7%qO2S3rQ3pQ3rQ2vQ2wQ2yQ2|Q31Q32Q34Q2{Q35Q!#B$-Q!#A{%Q!#Av%Q39!#@\+;Q3<!s%$=Q3!#<N$?!u9'S3sQ3AQ3@O4Q3CO7Q3DQ3G!#@6$!#@&$!#?y%3mf!#>p$!#?d%!#?Z-!#?Q$!#?E$!#?<$!#?4&!w&&!#IL$2fO1S3!#F1%!#I+%X!#jx$3uO1S3vO2S3w!wB9!w1'Q3tQ3v!wK&!sX%x!wE03n!vX&!v^~3@Q!#D{'!tR%y!v^Dw!v^WS3zO4g015`S3{Q3JQ3KQ1eg017dQ!#BG=S3|Q3MO4!sX&2bQ!s7&S3}O2g01;0S3~Q!#YN$k!#3|EjO2S40!~Z,jO2!#512eO2S4!#5/&d!wT%2S42p+01W!wf&d!|,2d!{m$43!|,3h!s>%4O1S45!|,,!s7%6O2S47Q45Q47!|,~!v''O2S48g01<@S49Q48!xWC1T!ve,!sh'!xiCS4:!xl5S4;!vU-43!uh&!un@p-0!u7$!ut1g01<gS4<Q1>f!uF$=!u~'g01=ES4>!v'7g01=iS4?!vG9!v^FUO2S4@Q3Ag01>MS4!#M+$3O2S4B!vd&g01?0S4C!ss7f3O6S4DO7Q3UQ3<!w{C4@Q49Q!t$+S4EO8!wk;i2<4__x1pB012<i2=4__p!s4%=!va&1\!#S_$f0O2f!#X?&U!v]%F!#>:,<!s+$=f0Q21!|W+fyO3!x`A!x]5!xZO!#Up%WQ16O1S4GO2S4HQ!#Um'4G!#Um+qQ1d!s7$S4I!#Ux'4J!s/'K!#U;%!#Uc$4G!#Uc+!#U]%4L!#U]/!sk,!#U]%4MQ34Q4Jf4Q33O1S4N!zE,!#PD&@6S4OQ36g01@VS4Pg01ABS4Q!sD%AkS4R!sR$eO2S4SQ!s?$Q!s:&!$Ac%2S4T!s9'`O2S4UO3S4VO3S4Wg01BTS4XO2!{_'O3S4Y!{d-C@S4Z!s{$!{j$2O2S4[f1Q!s;%!~z&f3Q!sK/!zf$\f3!sE'O4O4O4!#3G'!|B9!zaB!{h%2!#3^']g01C^S4^g01DES4_!t]$s!sO'wO2S4`O3S4a!#3|'!{q&!tM:!}d:!|o:5O6S4b!u&@g01DhS4c!u5$BQ4aO3Q49g01EKS4d!t}&11Q1s!w<%e!tw&!}lL!t$+!ur$48Q4]O3O3S4f!~,$!t1+7O3S4g!~;+hO8!~==!~5'>4__x2!s4$>i2?4__x!sB%?!~I1!s%%HQ1>f!$+~%f2O2O3Q1\f4!{_$E!s?+!y,$iO2!$+1&4j!sG&2!sG$!#8@$f3O2O2!|;1!#370>!s+$?!#3C'1{!#sK+!#<e'25O2!#3Z+cf|O!#3J$4i2@!#[A$!s6%@!#3l4i2A!sH%!s<%A!sN-!#4&a!#9^-1>Q!|v,!|L'[f!#<]'O4S4k!|AC!zr;E!zu;4O6S4l!{sE!#8}F]!|g3!s[G!zr+]O3S4m!{Y'!zPD!zH%!z:%S4n!z=-!#lR%f0O2S4of2!#9f'!s0+!yy$!z<%p!ylB=S4qf0Q2Ap+01m!#{'+i!xR%!y$%!#:8MS4rg01JYS4sQ1?!sk$Q1?!{]%!#D42fO2S4tQ1Lf0!#59$u!{l$i2B1n!uo$B!z&O4HQ4KQ4LQ!#9\&Q!#9U3!z?:4\!#7RD!z7;b!#4aI!#@u%[O2S4vO3S4w!y4$!#5Y5!z_X!t5%]!#8[&X!#9+'xO3S4y!t:$v!z}Q!sy%mQ4xO3!sf$g!zzW!#6<%S4z!#6?0\f!$=1%f0!$:L+!z~%4p!s8&!yJ$4pf4!#5uMS4{f0Q2@!#JS%o!z$$20!{?,l!z8%6!{?-@!{E:!#5_B1MQ19Q42O2S4|g01fSS4}!#L@0~O6S50Q!{s0g01FRS51!{{'!#Mg'!#8a'!#Mb+kO2S5!#d_$4t!v=&u!$Ar,O2!|7U!wK,!{}+OQ36Q4P!#B+/2aO2S53!s:1_O2S54Q4UO3S55O3Q4XO2S56!si3!s^3`O2S57!s:'SQ4TO3S58O3S59O3S5:Q!#Bq0O3!}_3!s+-!#Bb&4!#B\%6O2S5;O4f2!#9B+!#C7'!sI%5O2S5<!#C#-S5=!~TDg01EnS5!}G]!#@9&!#C,+2Q2hO1S5?O2S5@O3S5AO3S5B!|p$x!}X+!t&FxQ4v!}P&!#L6'5C!#3Ob]Q4^Q5A!#DqI!tvG!un%4O2S5D!s4'oO2S5E!u4&!#4F&S5F!#=<e5D!su+G!su+!x1Xf!#=V,xQ5DO3S5H!whN5HQ!uZ+!wh,I!#6?$S5J!#6FPi2C4__x4!s4$Ci2D4__x5!s4$Di2E4__x6!s4$EQ!~?5!#3s&f0!#Ep%!{v$KO2!#>r'Ef2Q1[O2f0O2S5LO2S5M!#Fe%!#F'$df6!#Fe$!sS$5!}'%N!#:p$5O!#?h%!s;$P!t=,4!#Ff-5!#8/$Ef6f7O2S5Q!#82'5Qf8O2f!y:$R!#863!#8BBC!s+$D!s+$!uX$!#GB+L!#6B$1p+01l!#8R'!#GZ+1!#GZ-7f_p!#o=&cO!#Y[$4i2F!#GB$!#8O$Fi2G!s6%!#8Y$G!#8k;4|Q4~O6O@i2H2A!xE%HQ3XQ3`Q3kQ3lQ2_!#h#+!s2$!#T7%W!$-3,5S!#h4$5T!#cp9_Q5S!#cg%5S!#h4:!#cm~!#cm'?!tR+!#gJG5T!#gJW3zO4Q!#ce'2_!#c3&Q3}O2Q!#c--!#o=03\Q3]Q41Q!#bC$S!#L4S!v<bsQ49Q3s!v4C1T!t~$d!#a=D!v<5S5U!#a:iQ!#a'+!#NGU!#_l-!#_?>!#5:,=S5V!#_2+4of1O2Q!#^y6S5Wf0Q25!xM+fu!#^|~!#JtI!#A2/g01FlS5X!s1%GU!sK$dO2S5YQ4SO3Q4V!#An%!#\p,5Z!#@~E3Q4\O4S5[!#@w1!s2+!#\_`!#>9$@!#>9I!#M#Y!#@x%!#[Aa3s!#[A&5\!#Kb/S5]!#KeV!#Z{6f2O3Q!#ZP,4i!#KMN5^f0Q23!#ZG64O2!z},_fx!#KRg4rQ!#K-2!#<u'!#5b,|Q1dQ40!#Jo3c!#Jov!#J5=!|,$Q5YQ57O3Q58O3!{z4O3S5_!{|9<Q1>!#>l$`!{q/S5af1!|H85Q5;O4!#ev0!|;C!#ImoXQ2!#tV$5b!ua%!#Id-!#I+jb!}qJ!#H6D!#Gaa!}K%!#GS+!#Fs+c!}TVC!#Fc$!#F[<!#F#'f6O3Q5OQ!#EY05KO2Q5QO2Q!#E3bS5d!#E6P0!~I/7f[!#E64!s+$F!s+$!#DzGI2A!#;6$IQ3XQ3aQ3jQ3lQ2`!#Dz,`!#Dz'2=!#Dm%e!#Dm9`!sI$!$KJ$=!#Dm~!#DmH!tR$!#DmHe!#Dmf`!#Dm<!$4D03^Q3_!#Dm+OQ!#BJUQ5VQ!#@M$:!t,+fq!#@M~!#@MH!#?b9!#6:&2Q5[!#?Ms!#5m%ZO2S5f!#?X~!#7:65f!#7&'!#?n5!#?$XQ!#>/$7!$a?+!~d,3O2!x_,[ft!#>/~!#>/%!$zO/Q3\!#>/3f!#>/p!#=@3!#<y,5<!#{t'!yj'6Q5;!#{jH!#<torO2S5g!#<o|g!{03!#;6e5df0!yk/!#9iA1o!z'/7fW!#9idJ2A!sZ%JQ3XQ3bQ3ip+01`!s4$cQ3hQ3lQ2bQ2fQ2cQ2gQ2kQ2q!#96<3H!t>5!$=T+fQ!$=L'j!$;6$5h!#:[9!$_#$p!$=<%!$=1~!$=1:BQ3AQ!$<~D5h!#:KV!#:H%}!#:K&f!#:K&O2!~V$!$jH&gO1!s3$!$J,,lQ1DQ4tO!$;i&!$M\%2O3S5i!%',-!%F}70O2S5j!%<|%!s3$kO7i2K1!$`=$KS5l!tO&2IQ5lg01K7S5m!t`9!t]%!tA=5jQ5kO7!t$%p+01GQ2IfLO6!se,k!se>2J!tv%Q2IO2S5nO7Q!tX/h!tX&H!s90f0O3!t?,aQ2IfMO6!sL0g!$n=%S5o!#>U+m!tWA5n!#{$2gO2!wH&!$Ok$O2S5pf1!ze&fO!$@00f!#J@$q!$@02j!s>%rO1S5s!sX+Q5r!s>%tQ5sQ5tQ!$=n6!t8-5q!sN&!s+%!#@3CK!uc,ff!#@4[!tHH!#@4C!#]63!$+W[l!#7oAmQ3A!#},8h!$'8N!$'5-f!#fU$Ef0f!wv$u!#{2,!$2K'!#jB%2!$2&4!$'61f0Q2HQ2J!wd-iO4!wd-!#?7Z!y@T4nQ!$+j,o!#|Q+k!so%5!tc-!yII!#@\'f!$+b;hO2S5v!$+b+5w!vL&!#@R,!z2_Q4zQ!$#%/21!$#%$2!uV,n!tW%!$#%l5pO2S5xQ!#~|$!#31+yO6!v22!#Ch'!#47,!#~u+2J!yU$5v!ys%5w!sM,!#Co3!vCH!#Cl1!#Zl'59!#ZK$!#Z}27Q!#~S'!#}b=5af1Q!#|mE!#D':5C!}{D!#Ce-!#Bn-J!#BlZ!v%351Q5L!w'$u!}k&!#Vm%!#vY$z!$-A+Uf5O2!#W6+3!~M/4O2O2S5{Q5N!#uc+Nf7O2!$=l$!#WMRf0!#9A%m!|<%n!#DO+!#38/9p!$,|&eO!zO%4i2L!#u/$!zY%Li2M7!s6$1!#@I$M!{&<5xQ5y!#DY$N4Ein'!s>$Ni2O2Zi!s2$O!#<C+!#=p$!$e_$!tr%`O6!$`9%!#@J$kQ1DQ41O1Q42O3S5|!$`6'fO4ei2P2A!tN%PQ3XQ3dQ3g!#EW&e!$[I+2eO!$[A-YO1S5}O2S5~!$[9A2eQ5}!#vP&}O2S60!$[9~!$[9C!tR%1!#E9C~!$^q^e!#HC'5}!#HC$62!vF:!v=$60!#HC~!#HC@61!#HCH62!#HCfe!#HC1!%oY$!$e0+!s8,]Q1BQ5i!%Lr-!#H+2!%-?%f0O2O1S63!xZ$J!#s/$KSS64!$x:$20iS65!$J@$35!t,$O3Q1UO4i2Q1ipB012QO7i2R1l!s3$R!#]P-!tN=3q!t?+Q!t:%Q!t5$!$^G+!t=2!t8%!#^5+CQ!$[mU!#E$+!%P-,fe!#^6~!#^6H!#:r1!#:a%4Q4W!#:a3!#wC=!#n#3<O4f5!#wF,2Q5`!$9F-\!sD/!#_3b!$JB$!$8i&5?O1O2S66!|&&S6!$DEi66O3S68Q4^!$4J&E!tD&2hO2O3S69!#`Sa!$N<87O6S6:!#[4I69!#`c<!$Tr$!#Z%_=!yS6!#=v$4O2S6;Q!%<R&f2f5O2Q1Ef3!sA%<!$U4$!%[T%f2Q5zO!$F/-5{!#yN6!#nRH=f0Q2D!%;4$22O1Q1R!%;242!%=6$1!}6-OfSfhO9!}:-!#bgw!#4;,!#E}+46!#bm2!%\;,!#bnh!~:8!$Dz%bO2S6=Q5:!~E'!sM26=!#FDG!~c=6!#z@%8O2O4f4!~j0!s2,!#zr67O2!#3B/!#zOf!#GTC!#d\'!$BN-5O2S6!s4'3u!~C%?!#dg1!~ME!#4/a!#3y$6?!#e-3J!~,dEi2S4__x!#\h$Si2T4__x8!s4$TQ!yh;!#Im'1Ef0Q5N!$A8$O2Q1V!~^,3f9!~^%7f8O2S6@!$A,$5Q!#J3-7!#J3-5!#J3-!|+%6@!#J0'6@f9O2!$A6$!#z]=!#zcI!s+$S!s+$Tf0!%GN%n!#3@,p!#h/8!%Gd0n!#3X$S6A!#3[,7fKfOp!#h?+=!#3e,!#h?K!t/&!#J<%_O6Q1hQ!#I|/3ei2U2A!#4S$UQ3XQ3eQ3fg02!%Su$!%'F&!#SO$g01W<!s=$p+01jQ3YQ3Z!sE$f}!#F9T!#XC0!v>,fh!so%!#XC]c!#XC+41!#X0'!#X,4!t|H!#X,J1n!w-%!#Z]2e!#X,m3ZO2S6B!#X,%!%3N'6C!#X,-c!$X$$ZPS6D!%7i%gO1!v$-!~3%B!zA$\Q1TQ41f0O2Q1zf0!vR+p!#9%$O2S6EO2O2g01XYp!%7@$!v]&eO!#eL0e!sU%F!#eL2i!s>%GO1S6H!sX+Q6G!s>%IQ6HQ6I!y?;p-0!s%5Q!#:;=54!$X+,U!$4~+!#YY4!$>>5O3S6J!#}\?!#9d1\!#:5/!s2-!s4$!sa1!s6'5a!sO1O!$c{Z!#:,F`!#FT+3u!w8%KO3S6LQ4!$jh/!#w<A3A!sw&6L!$6I+!sw'MO3!#:gK!u&F6KQ6MO!$W:0!s}a@Q49Q6K!#;D3!w4:!#Gj86O6!sX;6:!srR8!sr=!sX:9!sXT:!sXT;!sX>!z@W`!yzZ4`Q4v!yj/!t~:<O6O7!s$0!#@[\=i2V4__p!#8q$Vi2W4__p!sZ%Wi2X4__p!#Tv$Xi2Y4__p!$[:$Yi2Z4__p!$[:$Zi2[4__p!#AC$[!#4kD!$sK%Ef1f2O2S6N!#71/6N!#cE$!#@P$6<!$[+$6OQ6;Q51f7Q51f8Q51f9Q51f:Q51f!s?$<Q51!t%%f4f3!sw%3!$[N%!%hx%f=!s-%!s$'!#A:Q=!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[f0!uV&!#@h+9!t[%9!#LB1!#M|00O!%d8'O!%d:&!&',&!sh,2>!sE-!$'0'!sE,9!sE/c!sE44!sE/^!sE40!sE,p,1S!u/-x!s_-3!s?-!%VI'!%c6$6!&0L$!sS%!#gr8f9f8p!#gg+>!#>g,!#_LH3i2\2Hx!z'$\!s+$;Q!#>4'fO1Q3Y!%Ej,3eQ6BQ6CO6!#C5T!#<_/Y!#O$K4!#ZR$!#Ny=!$xAE!#YshBQ66O3Q4^Q4y!#8W2!sfA!$S0$!s['!#3hV!~Q1TQ1U!}L%!#LW&1!$vY$pO3Q1Tf2Q6<!$R<GC!#K=56AfKfO!#EK/!#GeW8!#DK&tg01]1S6PQ17f0O2S6Q!{X$Q6QQ1EQ!$~v$!{Q,!%S@-m!%S@9!v3$B!t2-1Q!s{-!#EG$f2f1fC!#EC/6F!#DY%!#D_?!w20!#CS9!#Bf%`!#VRC!#CA,\!#C/~!y|%!#B6$YO2S6RO3S6S!#C&ZSQ6>!#BrqR!sy$!#BrsR!sr4!v`WB!vG0S6T!vJHw!v?+!#>vXQ!~40!#=_&0!#=_$U!%Dn$zf1Q1EQ6U!#=_'!#=T$!#=3$3!~V$1zf4!#zp%[!#<{R!#zG4!}_%9O!$&F,!#9[-7!~wSO!#b$&!#9W'!#9:$O;p!%ac$Q5m!#r,1e!#r,-!%{w&63!#4Z%fO!%{c&!sw$Rp+01]!#WS0^!$8S%!%|X6fO!%|X-e!ss+!$<y7!&#>&5!&8}$S6V!s:,4!$V@,O3S6W!sA,3\!&+v-S6X!sA'<f0!&%C43q!t[&gO!%~5:!%[A$6Y!s;$QQ3qO2S6!&/?'!w%+K!#uqA\Q!u7%!tz%!te-!$<T,!tm4!w?+!tm1!t[+63O2!tX4RQ3X!vF-!&9\/3\!vW1[!sA-^!vW1\Q1\Q5o!vM9!xw,S6]!vP3!$<r$6^Q6ZO2S6_O2S6`O2S6aO2S6bO2fXQ3XQ6[Q6bfT!s1$\Q6afPQ3XQ5oQ6`fL!s<$]Q6_f0!s1$^Q6Z!z+%!#j25!#9E@!$;?T6T!#5&'6T!#3cH!#3Q&T!$:@$Q1T!#J5$!~a5f0Q6AQ1QfJ!#xM/6i2]!$,S$!t+%]!~?-!#}63!s$'!#a^5!$,,1i2^5Esum!$,g$^Q3fe!sg/O4!%k]%!#af&!%ey36ei2_3HGR!u^$_i2`3_H!z#%`f1f0O2n20110!s#$12!s/&i2a1H!sK$ai2b3_H!%T[$b!sX=!sS'c3_H!s3%c!sSEd2_!t4%d!sR?2!sR$e2M!vl%ei2f3Ho!#~u$fi2g3Hao!s3$g!sl+0!t@;h4Eout!s4$h!sTEi3Ei!%A}$i!sSEj2Lh!s2$j!uoEk2Lp!s2$k!sREl2Lw!s2$l!vCEm3HIN!sS$mi2n4HOUT!s4$n!u5Eo5Hstrm!s5$o!tdEp3HPB!s3$p!sSEq3HH!#nq$q!sSEr3HPV!s3$r!sSEs2HW!s2$s!sREt2HS!s2$t!sREu3Hs!wh%u!w<Ev2H!#Wp$vi2w2HM!s2$w!w9Ex2Z!zw%x!sRC!s+$O!sxEy2Zs!s2$y!sREz2C!zn%z!sRE{2C!v+%{!vYE|2C!zn%|!vXE}3Ho!#3a$}i2~3Ho!sl%~i304Hao'pB013!s:%^i314Eor!s:%!s[%Ni323Hz!s9%2i332HR!s2$3i341v!s1$!#\$$Bi351!w3$35i363st!s[%6i372s!~o$37i382hd!s2$8i392p!sh%9i3:1!uI$3:i3;1!|2$3;i3<2m!tV$3<o").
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
