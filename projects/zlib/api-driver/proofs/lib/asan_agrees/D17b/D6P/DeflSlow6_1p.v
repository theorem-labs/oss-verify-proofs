(*                   (zlib 1.4): the P twin of flush's 1.4                 (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Callee6p TreesRod6p TreesApi6p DeflBlkApi6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DeflSlow6_1p () := KReplay.lz_vm "#$#/I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees2E16MemRel:in_frangesC<!snT4D17b3D6P<DeflSlow6_1p3FXG4Walk2GD!s{u<region_facts!v8,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!vo?2!sD=8positive!sKI1!sKG3!tw<3pow!tx@1!sa=add!uw>t!yJY8DSLayout8p_window!tO=mulC:!t3T8ZlibSpec6zmodel!xq$ateState9ds_w_size!u5b6p_prev!slehead!u\s<ds_hash!u_g=p_pending_buf!txs>ds_lit_buf!w[istrm!slZZ!sl'zp_out!zV<6of_natC!#3>09Datatypes6length!vIs:cs_out_rev!t%s7ds!vW%!zFscs_avail!vn$!w\a5zp_in!tpf6ZIface7arr_len!ujs8cs_inpu!y63!#9N%no!yo=3sub!#;3t8apart_ijK!zo;3nat!#9_-!sE72C4!u+&9micromega;ZifyClasses;rew_iff!z]$!up2Peano2lt!siB5mkrelI!tU@!#=%34Znat5Nat2Z6inj_ltK!w>72eq!#;14!sb-9is_nonneg!wd<>pow_po!sN'!#>u74True!#>v=:pow!sf9!u^,:comparison!sp>7!sL%e!w|<4list01I!w:5:ZM!wE,!s|$!y~$00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool00K!sFA1I!|{;0!tZA=!tZ0C!yQ<4find!#90X:FillWinMem5apar!#77,5Lists7ListDef3nth!u~=prod00!#8tU!#7=0BlkApi6p:zr_!#KD$s!szl<DSLOW_FRAME6K!u@A1!#37A2K!#37L2!{?D5Psatz06!sOK!tLO1!#4=?3!sD@2!#4=E8!sJF6!~\E3!sIE4!sIE2!#3JH3!xL<6option!so8!t:25!uoF!sJG3!sJF!wOG7!#3k8or!#:P3!s@%5False00I45stdpp9bitvector;definitions2bv!#55-!#Ry3N02I!vkC0!#Eel3arrI!#Eaq5cstrm00!#Z4uRZ!#M5<modulo!#\A_5cell!#5w[2DP5DPImg5psegs!#JRqge!#L9b;zsl_scalars!sqb9zsl!#K5%!#9Dj8zsl_outA!yMu6RZmisc!t#u3CSTC8!s|T7CatExec6wbyte!wRZ:SymEx2Expr2zwC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!tO%!zhqset!#P]umapped_i!#C;59SatDivModCZ_mod!#LY%!#Mp&!~p_6!tE%!#Yk;3fs!{im3ZRF!t8=snd!t8l5rod6p!v8`9!s7$_ou!x[v3GDo!#Wn78eq_ind_r!#St73and01!uL`Acells_write_other!#A8H!#NNE7!spD!#Ed%5!sOK7!#4&]D!#ad$_!~g1!vt76!w:%C;!xTn;!w,$16_set!udK!#F,>3Pol!#nr>1Z03!#5<l;!#`R%_s!#=&cA!#=&,_frame!swb8zsl_SIZE!vL6!#LA:!#q~<6to_nat!#c3r9!#gz$p!#3Bv9!#>'$_st!~g`;sub!#yU|6in_GDo!#bxA7!#cc%!sMB9and_morph!#628!#dM$fl!smB6mkapp!#eGB3inj!sI68ZifyInst7Inj_Z_Z!#eKDappC!#MA?;bv_unsigned".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
  ltac2:(KReplay.run1z (kr_t_DeflSlow6_1p ()) [] "#%gCp%1p%2p%3p'2g0000S10g000Ng001Vf0O2g002kg004JS11Q11g004eS12g005AS13g005_S14Q!s%'g006DS15!s4$5!s7&iS16O1O1S17O1S18O1!s$,S19p,2spO2Q12!s0$g007NQ13!si$!s^&:!s6$5!s%1!sB&;!sq,<O2S1=O2O2S1>Q!u$$Q!t{$7kS1?p,1S!t5$g008IS1@p,1S!t7'!s%+5!s+15Q!u'%A!u'/!t@,BO2Q!t@'CQ!vB'8fS1DQ1?g009BS1Ep,1pO1!tJ$Q1@Q!s7'g00:JS1FQ1:g00:gS1Gp,2dsO1O2S1H!t%-I!uC+!s|%<AS1J!s|3!s7&Q!s`0K!s`2=GS1L!s`3!s7&Q!tY'>MS1M!tY+!st-N!st2?jS1O!st3O!st+g00A7S1P!sq&!w2-!x&&QO1S1R!t10S!t12BVS1T!t13!s7&!x'4;O1S1U!we,V!t#-W!t#2C\S1Xp,2z!t$0!s8'Q1@g00DbS1Yg00EBQ!|%$Ebg00G=S1Z!v<'!wq$[O1S1\g00HUQ!sA-S1]!uQ0^!tM/J2S1_!tM-D!tM$!s8'g00K7!tB%LI!sz/!sw0`O2S1aO2S1bO2S1cO2S1dO2S1eO2S1fO2S1gO2!tD$>Q1gg00MbS1h!{}+N;S1i!}'$!vh44Q!wc%j!{T/kO2S1lf3!t~$f3!}o&O2O1f0!t1%!t%$CQ1fQ!t5'Q1lf7!sW%7!sW2!sN%1Q1IQ1e!sW0;!sW%;!sW2!sN%1Q1KQ1d!sW0?!sW%?!sW2!sN%1Q1NQ1c!sW0C!sW%C!sW2!sN%1Q1SQ1b!sW0G!sW%G!sW2!sN%1Q1WQ1a!sW0K!sW%K!sW2!sN%1Q1^Q1`!sW0O!sW%O!sW2^Q1`g00NXS1mg00P3S1ng00PRS1oQ1n!yB$Q1S1pg00Q\S1qQ1nQ!sA&!yo&?!xM$6!zk%rg00R4S1sg00RYS1tQ10Q1qQ1YQ1Dg00S8S1u!sj$?g00SZS1v!sH$?O2S1w!t$'!sx'Q!sD&!t-,xO<g00T4Q!{}%y!{X%Q1\O2S1zg00TYQ1:Q!#7S${!tn':O2S1|!sR'<!u/,=O2pB1000S1}!s/'~!sN':O2S20g00UAS21g00U]!t&%f1O3pB0000i202HapB0120S22Q20Q2!}<&!t'-pB1!sF$3f1Q1vg00VAg00Vg!t4'O2Q1|eO1S24Q1}g00WHS25g00WhS26!wJ$XTS27Q!s3&Y4S28Q10!s3%RS29!s3'Z0S2:g00ZTS2;!s;'[?S2<g00[^S2=Q2=g00\>S2>g00\^S2?!~h%]IS2@!wR+2Ag00]lS2BQ!s<&!wJ+2CO4g00^SS2DO7g00_3Q!t;&Q2>O2S2Eg00_Uf0f2!ue%`GS2Fg00`gS2GO2g00aGQ!s8$aaf0f2O2Q2GO3dg00bM!tQ%f1O3O4S2Hi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1rf0i247__arith!s<$4i256__sat1!s6$5i26!s6%0!s6$6!s<'74cstr!s4$7O4Q1p!zy$!zR'o!s%=nO1O1S2IO1S2JO1S2KO1S2LO1S2MO1S2NO1S2OO1S2P!z;&!{G'!#?`$QO1S2!s'$RO2S2SQ1sQ!|J1Q1u!|+5xQ2PQ2R!|5&!sb%TO<Q1yQ1zQ1{Q1~Q22Q23Q!yp$Q25!yY$Q!ya&Q!y\&Q!yW&Q2:!x8,<Q!yC$Q2>Q!y9$Q2CQ!x|+!t9%UO4Q2DO7Q2EQ2H!wh%!w\%!wS&2Sf!w$%4!w$%!w4/!w+'!yc$blS2Vg00d3S2Wg00dO!ur$0O2S2XQ1ng00dog00fCp,1Sp,2spp,1pp,2zp!#:\$6S2Yg00gY!s_%!|i$?O4S2ZO4S2[Q2WQ2X!v`+2YQ2ZO4O2Q1mQ1nQ2I!x['nQ2I!}F$!wI:n!t$$w!sX$:!#4N&:O2S2\!w?|A!w?,!t9%]!w?C1|!w?E!uh&2IQ!zS+:!xG&^!us9!uj%2\!z4&!z%~]!uh$!yvE^!yvGQ2VQ!xp+2I!xk5J!xk-J!#:t/!#J#'2_O2S2`!y'CJQ2_!}D'!sX$a!y'~!y'+!t9%b!vLD`!y'MJ!y'+2_!y'&c!y':!uj$2a!y'~!y'&b!y'Jc!y'UJ!y'5K!y'-K!y',!v%$d!xvCKQ1!#7<&!sX%e!~{~!~{,!t9$f!v?Dd!xvMK!~{,R!xv&g!xv:!uj$2e!xv~!xv&f!xvJg!xvUK!xv5L!xv-L!~{07O1S2hO2S2i!x~CLQ2h!~v'!sX$j!~v~!~v,!t9$k!vGDi!x~ML!~v,h!x~&l!x~:!uj$2j!x~~!x~&k!x~Jl!x~UL!x~5M!x~-M!x~04!#8~-mO1S2nO2S2o!y3CMQ2n!y3'!sX$p!y3~!y3,!t9$q!vTDo!y3MM!y3,n!y3&r!y3:!uj$2p!y3~!y3&q!y3Jr!y3UM!y35N!y3-N!y30;O1S2sO2S2t!x~CNQ2s!x~'!sX$u!x~~!x~,!t9$v!vGDt!x~MN!x~,s!x~&w!x~:!uj$2u!x~~!x~&v!x~Jw!x~UN!x~/!u33p-!#K]$!s%Hg00h9S2xQ26g00hYS2yg00iES2z!sD%inS2{!uF$KO2S2|Q!s?$Q!s:&IO2!s1&!#ZH'O3S2}O3g00jWS2~O2S30Q!t/$Q2y!sd1MO2S31Q2}O3Q!sP%2!sP:OO2S33!sP/4!sP91oQ2PO1O2S35!sU/6!t#:PO2S37!sP/8!sP:NO2S39!sP/:!sP:LO2S3;!sP/<!sP&!s/,!sb'!t=+!tp+!uP+!v'6!wD2J!wD,n!w?$3=!tA+>!sl'>!su3!t/,6!tS4!uI43;Q!s{-?!sN'?!u>W!xv+!y#531!t5/@!txN!tbZ!t1+!vF5!tLP!xHY!t1+!v04!tLG!vT,9!vT/A!tb=A!tbO!v0Y!t1+!wV5!tLP!v052!tL~!tL&!t1+!|DY!w@b!|-=!~a533!xa/B!tbsB!tb4!v0>!tLG!wVP!tL5!|->!tL}!{pG!w@}!~zG!tL>!#4HX!urk!#7<X!urG2!tL~!tL&!{Zb!w@b!~dF!tL5!~v,7!~v/C!tbOC!tbF!v0P!tL5!wV>!tLG!{pP!tLk!{pY!w@k!~dY!sw+!#42F!ur}!#6~F!urY2!tL~!tL&!{Zb!w@b!~dG4!tLs!#A>a!w@b!#A>F@!tL~!tL&!{ZG!w@}!~NG!tL>!#3tX!urk!#6hX!#Ira!tLk!{Zb!w@b!~NO!#>'+5!#>'-D!tbaD!tb=!v0G!tL>!wVG!tL>!{pG!tLt!{pP!w@t!~dP!tL5!#42O!urt!#6~O!urP2!tL~!tL&!{Zb!w@b!~dGB!tLs!#A$X!w@k!#I\X!tLt!{ZG!w@}!~NG!tL>!#3tX!urk!#6hX!#I\X!tLt!{Zb!w@b!~NY!#VhX!urk!#Y\X!~Nk!tLk!{ZY!w@k!~NY!sw+!#3tF!ur}!#6hF!urY2!tL~!tL&!{Zb!w@b!~NG4!tLs!#@ja!w@b!#IFa!tLk!{ZG!w@}!~NG!tL>!#3tX!urk!#6hX!#IFa!tLk!{Zb!w@b!{Z/!$2b$O3!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$`Q!$rr+kCS3EQ10Q!s+-g00kaS3FQ10f8O2f4Q!s2%<O2O4f2!sQ'!s:$:O2f6!s2&>O2O4O4f1!ss/!sB&9O2f5!s2&=!sn$3!sF0;O2f7!$Hb&O4!$GL$!$tN'l?S3G!$Hm6g00lcS3H!$I18!$IH=g00mGS3I!s1&jS3J!s1%nMS3KQ10Q16O2S3L!$^b&9O2S3MO3S3NQ!s-%Og00o0S3PQ!sW&4Q2m!$F+$Q!$JF'!$Js>!tL$Q3Q!s/'!sl%5!sl$S3RO2!s9'UO2O3O3S3SQ3PQ3N!t+&O7g00oWS3TQ2=O1Q!vA9Q!v<VQ3OQ!uN,AO2S3U!uIOU!vT'V!$FH$V!u-2Q!u%~Q10Q2QO2S3W!u%OWg0109S3X!wQ-8O2Q2f!wA%Y!u9~!u971;O2S3Z!u9OZQ!u4%2]!sj'j!yO'[!wG~!wG8mO2S3\!u4O\!u447!yS%]O3S3^!wE~!wE8!yX$_!u7O_Q!ty%`!ty~!ty8!$at%2S3a!t~Oa!}['B!w-%b!u-hg010\S3c!sB:1@!s?7f@O6!u&B!#6a&!ua'dQ2B!u@'N!%,C,!%8;,3R!%86,3e!{r$!uS,!w<9!u/9!tjBa!vX$d!wCI!u/%b!tXy_!tXU`!tXy\!tXU^!tXyZ!tXU[!tXyW!tXUY!tXyU!tXUV!tXyQ!tXUS!tX+g011d!sW7O5O7!s$1!#4|&g012!u5nJ!s+$!#DT'kO2O3!uHUL!uH+O6O8!s$1!$h::i284__x1pB0128i294__x2!s4$9i2:4__x3!s4$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__x7!s4$>i2?4__x8!s4$?i2@4__x9!s4$@i2A5__x10!s5$Ai2B!s5$!t\%Bi2C!s5$!t]%Ci2D!s5$!t^%Di2E!s5$!t_%Ei2F4__p!sa%F!$igQ12lS3f!%LW&if!#Hx&g!s-$!%HB$2Q1@f;Q1@f<f=O2O2Q3g!s,%!s_-1!s_&h!s_6VO2Q3h!sY42!sY&i!sY%:!sY+:Q1Ff;Q!%Ok%3i!s`43!s`&j!s`%9!s`+9!%Qe$f!%B|$3j!s`44!s`&k!s`;8!sY%k!s`45!s`&l!s`%8!s`+8!s`&9!sY%l!s`46!s`&m!s`6BO2Q3m!sY+1fEQ1Df8!s`&7!sX$Q3eO2!sI,Q12f9!sl%!sP%f9!#?j$!sH0:!sH0:!tr&;O2S3n!sR3<!sR0<Q!sH5=!sH0=!st&>!sM%!sO/?!sO0?Q1Ff@!x7&!sO1A!sO0A!#LY$!sH0B!sH0BQ1@fCfD!sp'g013FS3o!s6'!t0+!%MQ%if8Q1k!xQ'D!vP%O2Q3o!%IS'!s+S128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$Ff0!u#%!%Sz%9O2f]O2Q1]Q1\!%Vz-!%X-'!%Y1+!%YL'!%Z7&!%ZU,!%[@'!%\-&!%\Q'p,1Sf]!t=$f4f5f6f7f8f9f:f\OG!$v|$i2G7!%H8$8!s7$Gi2H!s7&9!s7$!#6O$7i2I3A07!s3$Ii2J3A0!$wT$Ji2K3A0!$w[$Ki2L3A0!$wz$Li2M3A03!s3$Mi2N3A0!#79$Ni2O3A0!#7L$Oi2P3HINpB012Pi2Q4HOUT!s4$Qf1f0O2n20010!s#$12!s/&i2R1H!sK$Ri2S5Hstrm!s5$S!sZ+1!sZ3!sU'T3HPB!s3$T!sSEU3HHD!s3$U!sSEV3HPV!s3$V!sSEW2HW!s2$W!sREX2HS!s2$X!sREY3Hsp!s3$Y!sS?2!sS$Z2Hx!sR$Zi2[1!s1%[o").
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
  ltac2:(KReplay.run1z (kr_t_DeflSlow6_1p ()) [] "#'Ypp%1p%2p%3p%4p%5p%6p%7p'2p'3g013cS10g014FS11g005_S12Q!s%1g006iS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g014dQ10Q11Q15!sE%:O1S1;pB1000S1<Q1<g015FS1=Q!s%$g016Tg0!sD$>Q!s%$g017lS1?f8f7f6f5f4f3O6g004JS1@g004eS1Ag007kS1Bf3O2S1Cg008fS1Df3g00:gS1Ep,2dsO1O2O2g00aGS1F!t'%9AS1Gf2g007NS1Hg005AS1I!ud$!u\&JQ1IQ16O1S1KO2S1LO2Q1Gf3Q1LO2O3f2Q1?f;f:f9!ts%O6Q1@g019aS1Mg01:dS1Nf;g009BS1Op,1pO1!sz$3O1g00PRS1Pg00P3S1Q!s8$K7S1RQ1>f:O2g01;kS1S!s5&O7Q1@Q1MQ!sy&<AS1T!sy'JQ1P!s%$Q!u0%UQ!sm%9O2Q!sh%9!sh5=GS1V!sh-!s['8!s[+8!s[&g01==S1W!s`'BVS1X!s`%p,2zpp,1Sf7!uu'>HS1Y!sQ$!sC$f7O4!s?%?QS1Z!s<,3!s<%@cS1[f<f;f7O3g01B<S1\!vs'O4O2!s$,Q1?f=g01CRS1]f<g01DTS1^g008IS1_Q!v/'g00:JS1`Q1Jf7O2S1aO2O1g01EXS1bQ1Uf6!x/$;g01FUS1c!w&$f7f5O4f9f8O6f0!vG&=Q!x#3!w-'!vL&<O2S1d!vO&!s3$e!w//>Q!wl0UQ1dQ!sH4!wL7;!wL+;!x%+W!sV&!wB4:!wB$Q!w=%>!w#%:!w=$Q1Z!s7,3!s7$[f?f>!s4%\f=!w@$:!w-3!tk'?!u54!tk$=!tk+=!yn1?!uC4!ue-W!sH&!u54;!u5/?!t|%;!u5+!s7+!u5'@f?!s4%\f>!u7%!u5/Q1?fAQ1]f@Q1^Q!y+-Q!y#%;!sM$1Q!xw%:!xw$?Q!xr%>f;f9O4f=f<!xr-A!u{9?O2S1f!u~&!s3$g!v%/B!v%4fQ!sH+W!sH&!v%4>!v%/B!up%>!v%+!s7+!v%'CfB!s4%\fA!v6$>!v%1!t['C!y{9@!x6+@!y{1C!ti6?!ti/C!tX%?!ti+!s7+!ti'DfC!s4%\fB!tk%!ti,Q1?fEQ1]fD!wj9?!wj0>!wj$C!wj&Bf?f=O4fAf@!wj-E!uW9B!uW+B!uW1F!uW6B!uW/F!uF%B!uW+!s7+!uW'GfF!s4%\fE!ud$B!uW/!t7'G!t76C!t7/G!s~%C!t7+!s7+!t7'HfG!s4%\fF!t9%!t7'Q1?fIQ1]fH!vf9C!vf0B!vf$G!vf&FfCfAO4fEfD!vf%!t}$I!t}6E!t}/J!tl%F!t}+!s7+!t}'KfJ!s4%\fI!u2$F!t},!sl'K!s[%G!sl+!s7+!sl'LfK!s4%\fJ!sn%!sl%Q1?fMQ1]fL!ui9G!ui0F!ui$K!ui&JfGfEO4fIfH!ui%!tZ$M!tI%I!tZ+N!s7%J!tZ+OfN!s4%\fM!tg$J!tZ'!sV$O!sV%K!sV+PfO!s4%\fN!sX%O4!u0%QQ1]fP!u09K!u00J!u0$O!u0&NfKfIO4fMfL!u0%ZfQ!tD%M!tD+SfRfN!tD%Q!tQ$N!tD%!sC$TfSfO!sC%R!sE%O4Q1?fUQ1]fT!t_9O!t_0N!t_$S!t_&RfOfMO4fQfP!t_%[fVfUfQ!t1%U!t>$RO4g002k!tQ$@Q1AQ!#B>%!#E&,DS1h!s4$h!#BX-iO1!s$/S1jp,2spO2Q1A!s0$Q1HQ!#B~%h!s%1!sh&k!s`'lO1S1mO2S1nO2O2S1o!t]-Bp,1S!s|$Q1_p,1S!tp2Q!tk0!t/%iO1S1pO1S1q!tt1!s$$2S1rQ!t9's!t9'DQ1B!#?/'O2S1t!tA%!#?C,`!uF$!#F-+S1uO2S1v!ss$S1wO2S1x!u1/!wt+O2S1y!sv'!x0+uO2!sa&zO2S1{!sa1V!sa,|!sa'V!tY/g00>MS1}!#Gf,S1~!sx%20O2S21!sx/g00?jS22!s}'!sz&!s7'Q1`g00A7!st&!w+$4O1S23!t#$24!vQ'25!tv1X!tv+26!tv'!s:&!wq4kO1S27!yJ+28O2S29!u%&:O2S2;!u%2C\S2<!|U$!t1%=!u,'!s;'Q1_g00DbS2>g00EBS2?Q1!s1$bS2@g00G=S2A!vB'!sj$BO1S2Cg00HUS2DQ!sD-S2EO2S2F!w_'2GO2S2H!t_/J2S2I!t_-J!yQ$_Q!s;+!#:u$g00LIS2K!t+1LO2S2M!t++NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2V!#3&%oQ2VQ1?fZQ1]fY!~p9T!~p0S!~p$X!~p&WfTfRO4fVfU!~p%!sw%@Q1sQ2UQ1?f^Q1]f]!t$9X!t$0W!t$$\!t$&[fXfVO4fZfY!t$%!sw%@Q1xQ2TQ1?fbQ1]fa!t$9\!t$0[!t$$`!t$&_f\fZO4f^f]!t$%!sw%@Q1{Q2SQ1?ffQ1]fe!t$9`!t$0_!t$$d!t$&cf`f^O4fbfa!t$%!sw%@Q21Q2RQ1?fjQ1]fi!t$9d!t$0c!t$$h!t$&gfdfbO4fffe!t$$!sw&@Q25Q2QQ1?fnQ1]fm!t$9h!t$0g!t$$l!t$&kfhffO4fjfi!t$%!sw%@Q2;Q2PQ1?frQ1]fq!t$9l!t$0k!t$$p!t$&oflfjO4fnfm!t$%!sw%@Q2HQ2OQ1?fvQ1]fu!t$9p!t$0o!t$$t!t$&sfpfnO4frfq!t$%HQ2OfQQ1\fwfvfuft!#=m%FQ1>!#DC%xO2Q1u!#;~%!s>-wO2!#7$,!sE4vO2Q!#5g+!sE+=Q2KfuO1Q2L!sZ0_Q2>Q2?Q1>Q2@fuO1O2O1S2WQ2D!s4%Q2!#Aj&AQ1B!s=,1AQ2CQ2WO2!s$,Q1?f{Q1]fz!vA9u!vA0t!vA$y!vA&xfufsO4fwfv!zI%!uJ-zO2S2X!v+22X!u}?y!u}>x!u}Cx!u}'YQ2D!s4%!u}5x!u}/Y!u}1!tZ1{!wx;2X!tr<y!trCy!tr'ZQ2D!s4%!tr5y!tr/Z!wo0p+01@Q1]f~!wr9y!wr0x!wr$}!wr&|fyfwO4f{fz!wr4}O2S2[!uf:[!uf<|!ufC|!uf'\Q2D!s4%!uf5|!uf/\!wX=~!y4>}!tXC}!tX']Q2D!s4%!tX5}!tX/]!w>2DQ1]p+01C!wA9}!wA0|O2O3p+01B!wD%p+01Af}f{O4!x2$f~!wJ3!sH$!uX=!sE%!u[A!sJ&!u^%^Q2D!s7+!ua4!s@,!ud&^!w<3!tC'B!tCFB!tC'_!t%&B!tC<B!tC/_!w#0H!w#&G!w#8!sc%!w&-!vO&!w,%F!w,,E!sP$p+01@!w3%!tF$C!w6+!uO'D!uOFE!uO'`!u5&E!uO<E!uO/`!{$4!t%4F!t%'a!sg&F!t%<F!t%/a!vP-L!vP&K!vP<F!vP3E!vP'J!vP,I!sP$!v2%!vP$Hp+01G!z`/!u54H!u5%!tp&H!u2<I!u2/!si1!sA$!s&$2!s\3J!s\=J!s\'!uz&P!uz&O!uz<J!uz3I!uz'N!uz,M!sP$!uB%!uz$Lp+01K!uz%!th-L!th=M!th'g01GgQ1PQ1UO1S2bg00Q1S2cg00Q\S2dQ2b!#js&!s%'2bO1S2eO1S2fO1S2gO1S2hO1S2iO2S2jQ1D!#QH&!#Q<$2k!s6$5O1S2lO2S2mg00R4S2ng00RYS2o!tg$dQ2>Q1Dg00S8S2pQ2bQ2kg00SZS2q!sH$kO2S2rQ2iQ2lQ!s:&!sw$sO<S2tg00T4S2u!u`0NO1O2S2vO1!v:'>Q2v!xr%uQ!#Kn$w!sA'CO2S2xg01IBS2y!vG$Q!#oV$AQ!}^%M!s3'!s>$S2z!s4'G!xG&LO2O2!#rA$!s+%g00TYS2{Q1JQ1mO2S2|!#Rh&JO2S2}!sh'mO2!s?'n!si'S2~!s/&3!xJ'!s\$31g00UAS32g00U]S33!t,%f1O3pB0000i202HapB0120S34Q31Q3!u1+n!tq-!sF$5Q!to&KO2S36Q!td,K!td,L!td+37!s/'8!t#&!tO&K!tO,!tI'9!sH&2z!tA1:Q!w$%S!w$2SO2Q!vu2U!vu6f2Q2qg00VAg00Vg!v8'O2Q2}eS3;O1S3<Q37f5Q!s3%=Q2~g00WHS3>g00WhS3?O1g00XTS3@Q!s3&Y4S3AQ1>!s3%RS3B!s3'Z0S3Cg00ZTS3D!s;'[?S3Eg00[^S3FQ3Fg00\>S3Gg00\^S3H!#Q\$]IS3I!{$+3Jg00]lS3KQ!s<&lO2S3LO4g00^SS3MO7g00_3Q!t6&Q3GO2S3Ng00_Uf!up+`GS3Og00`gS3PO2Q1FQ!s6$aaf0f2O2Q3PO3dg00bMQ1>Q1Bf1O3O4S3Qi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q2mf0i247__arith!s<$4i256__sat6!s6$5i26!s6%4!s6$6S3Ri27!s9%2!s9$7i28!s6%3!s6$8!sO%i29!s<%5!s6$9!su':!s<%7!s6$:i2;5cstr0!s5$;i2<4cstr!s4$<O4O2g01J3S3Sp,3memg01K7!um$>g00d3S3Tg00dO!s9%O2S3UQ2bg01KTg00fCS3Vp,1Sp,2spp,1p!#fu%2dsO6g00gY!s_%!y}$BO4S3WO4S3XO3g01La!sC&3XO3!#PW$[p+01T!{5$!~v$O3!#x4$M>S3Y!sB$O1Q1@p,3ROM!s6,g01NMS3Zg01OTS3!sl$PO1!{j$!sL%3Q1@Q3!s{$Tg00N;S3\!#aA%jO2S3]Q1jO3Q19g00MbS3^Q1FQ1;!v3%f0!zs$oWS3_Q1:O1S3`O3O1S3aQ!sP++01Vf1O1Q!sB%!||%i2=1x!}p$=!#A>/V!#:p%U!#:p;P!#:p2O!#:p&T!#:p+!uF$Pp+01N!#:p$Rp+01QO6f0Q!vN%V!vN2W!s6$Q3ZQ!vD%S!vD%X!sB%!vD-WQ!v2,Q!u^2Y!u^4!uY1!t>-X!t>2T!t>%!tj$X!t>/X!t>>Z!t>>!vo&Z!vo&Y!vo<T!vo3S!vo'X!vo,Wp!z>'R!vo%Vp+01UO6f0!uJ,Z!uJ2W!uJ%\p+01[!uJ/[!uJ>]!uJ@!t+-X!t+%!uT$\!t+/\!t+>^!t+<!vN&^!vN&]!vN<X!vN3W!vN'\!vN,!tp%p!z#$!vN$Zp+01!#_N$!u8+Z!u8%_!tF$!u8/_!u8>a!u8>!sf'`!sf>b!sf:!uv&b!uv&a!uv<\!uv3[!uv'`!uv,!uJ$!xg$Z!uv%^p+01!#aD$!tr%b!tr>e!tr:g01PjS3bQ!#PG-bO2S3c!s9$!#},%!u9&e!u9<`O2O2S3d!u</_O2S3eO3S3f!$,rAp+01dO2S3g!#{J$!s6+h!$$6,Q3f!tG-JQ1Uf0!sU%!vC,c!tZ$!v<$O4S3iO2O7S3j!sj1!#|m03c!tB,!uo$k!#|l,!sV$!#y]2p+01a!#y`,Q3f!sB%!s>$4S3l!sA$Z!s>13S3m!s>$!zg$fQ3f!s>&Q!xD%dQ3i!tR$!sm&!#58$!s$'i2>1zpB012>g01QHS3n!w`0d!w`<_!w`%o!w`/^O2S3pO3S3q!w`FcO2S3r!vD,c!$/p/Q3q!w]2!vq+!w^,!uK$!{$$]O4S3s!w^%t!sk1!$%M5!v&%2!tJ,a!s`%u!wh-q!wh9`O6S3v!wk-q!wS+`O4S3w!wk'!s>/3S3x!wk,eQ3q!s>+y!wn&cQ3s!tX$!sp+zO2S3{O2S3|O2S3}O2S3~O2S40O2g00NXS41Q1UQ2bQ2cQ2d!s2%!#I'%J!#EH$42Q2nQ!#M}0Q2p!v#$J!#M_%1JO2S43!#N4$Q2rO<Q!#M`1`O1O2S44O1S45!#Mc+44!s>%6Q2wQ2x!#IL%_!#M6$47!#IO+_!#IO4a!#IO5S48Q2|Q30Q34Q35Q36Q38Q39Q!#JP'e!t&&9!t&,e!t&5g!t&8:Q3<Q37Q3=Q2~Q3>Q3?O1Q!#Iv%Q!#Iq%Q!#Il%Q3C!#HR+EQ3F!s%$GQ3HQ1>!#I3%!vV%;Q3KQ3JO4Q3MO7Q3NQ3Q!#H+$!#Gx$!#Go%42f!#F>$!#GJ$!#Fo$!#Gf$7!#G9-!#G/-!#F}$!#Ft$!#Fl&!xY&!#TJ$2iO1S4<!xa%!#Sr%hQ14O1O1S4=O2S4>!xn9!xZ'Q4<Q4=!xw&!sX%?O<Q45Q!xD+47Q!w^>49Q!vxpJQ!#M3'!t]%@!vxD>!vxiO4g00blS4AQ3TQ3UQ1Ug00doQ!#J>=S4BQ3WO4!sX&2bQ!s7&S4CO2g01QcS4DQ1N!z{&!#5j:3gQ3hQ3dQ3ep+01W!}73a!|w%EO1S4F!}7-!s7$GO2S4H!}:0`!|6&I!|6,`!|65b!|68J!}:Bf!t&&K!t&,f!t&5h!sL&L!t,3M!}=t!vj%O2S4Ng00o0S4OQ4N!yMC1A!wL,!sh'!y_7S4P!ybSS4QQ4FQ!wZ+4IQ!vt>4KQ!v31p-0!uT$!v91g00kaS4RQ1>f!uc$SQ!#WH+l?S4T!vH7g010\S4U!vd9!v{FBO2S4VQ3Kg00nMS4W!s<$3O2S4X!w%&g011@S4Y!ss7f3O6S4ZO7Q3_Q3F!x@C4VQ4OQ!t$+S4[O8!x0;i2?4__x1pB012?i2@4__p!s4%@!va&1!$3@%f0O2f!#d@%1B!v]%\!#F,,?!s+$@f0Q1w!}[+f|O3!x}5!xzS!xwB!#_b%IQ17O1S4]O2S4^!#_j+4]!#_j+HQ1J!s7$S4_!#_u'4`!s/'a!#_u/4]!#_u34b!#a@/!sk,!#_}%4c!~K6!}}'d!~K,h!~K5j!#3O7e!{;,4`f8!#_s$4f!{H,!#ZB&h9S4gQ3?g00hYS4hg00iES4i!sD%inS4j!sR$UO2S4kQ!s?$Q!s:&!$Ta%2S4l!s9'QO2S4mO3S4nO3S4og00jWS4pO2!|b'O3S4q!|g/CS4r!s{$!s+%!|s$!{J$sf2!#4B&O4f!#4N'O4S4t!#4S'!}19!{PB!|W%2!#4j'ug01S2S4vg0109S4w!sL$;!sO'4O2S4xO3S4y!#50'!|`&!tM:!~S:!}^:5O6S4z!u&@g00mGS4{!tg$XQ4yO3S4|Q4Og01SYS4}!u$&11Q1l!w'%~!tz&O7S50!~aJ!t-+!ux%NQ4uO3O3S51!~z$!t4+8O3S52!#30&53O8!#32<!#3&&A4__x2!s4$Ai2B4__x!sB%B!#3>0!s%%FQ1>f!#|$&2O2S54O3Q1@f4!{d$_!sB+3O2S55O2S56!$<v&5!#F}$_f2!sJ$!#9X$f!$=D$58!}41!#450A!s+$B!#4A+t!$%$+!#L+'22O2!#4X+fp+01@O!#49$4i2C!#dn$!#4O$C!#4mWCi2D!sl%!sB%D!s+$!#5'H!#:|B!w+,!~U$Q4h!~2'!~;&g01T<S59!s1&eQ!#H<&5:Q4lO3Q!~=$5;O3Q!~525<!#?1'!~&/!w<$=!}v05>!}vC!|O;[!|R;4O6S5?!}P\!#;`Fu!~['4z!#<BQ!|e2;!|e+!#H/&!|NE!|F%!|8%i2E4__p!|Z%ES5A!xF0!#{o&f0O2S5Bf!#|'-!wS%Cf4!#<~&!|4%!|N%D!{}B@!s+$ES5Ef0Q!$%j$k!$Ik-Q1z!s:&!#V9%fxp+01g!|&'!{rX!#C]&5FQ3bQ2oQ1U!s+$!$Gt$!#Xk6a!~F%GQ2>f0O1O2S5H!~R$i2F1n!vR$FS5I!|VB4^Q4aQ4bQ!#=114dQ!#<K0Q!#<D&!#4n/!{r4!{h$4sO4S5J!{c[z!#7dP!#:^'!#~Q%2S5KO3S5LO3S5M!zW$!#8r+!#:pp6O6S5N!t}BuQ3KQ5K!tQ5!u\F5@Q4;O3Q4OQ!#9~'!|SP!#9k&!|Q&O!x/31@f!#Kn$_f0Q5!|>$nO!|Y%f5Q1Df2!#9p$P!|X&_Q5D!#5~%Q!#9XK!|_'R!$+q&p+01nO2Q1y!|g,!s:$!|b,{p+01jO7!|b-!#9\Y!s+$!#9R/S5SQ2?Q1:Q3eO2S5Tg01UNS5U!#f|,5VO6S5W!}D/g012lS5X!}L'!$Um-!#OM&!#a0&e!#d&$Q5G!vW%5H!$VY,O!#5%$F!#;&S!w},!#:y7jQ1>Q2fO2S5Y!s:&59!s+$:Q4kO3S5Z!#:u%[!#:u%S5\!sl3!sa+!su&!v@$]!su4!sC%bO2S5^O3Q4lO3S5_O3S5`O3S5a!#;|1O3!#;{2!#<%,4O2S5b!#G,-S5cf!#<M05O2S5df3!sJ,O4S5e!#3jAg00lcS5f!#;SU!#3l:iO2S5gO3S5h!}O&!~9'!~/HKQ!s^'!#Q9+5i!#4GD!#3jB4vQ5h!#I,`!#=yFx!u&+j!sVBxQ3KQ5g!#Hl,k!tf+!wWW!#Hj%!vd'4yO3S5l!wAOl!#6J'!wA-mO7O8S5n!#6TPi2G4__x4!s4$Gi2H4__x5!s4$!t@$!s%/!#37&f0!#IA%!{U$oO2!#@A$!#I8%5oO2S5p!#@\$qO2!#J9%!#IQ$J!{e%rO!$>T+f5O2Q1Df5f6!#>G$s!t7,3!#J--4!sE%tQ1_f5!st&!sY&u!#7{+uQ1JO!#8:%v!#7|3!#8&<G!s+$Hf0!#7o0i!#@?,!#5i&mO2S5!#XJ,9fa!#6$$!#7f$4!#7lRQ5TQ5VO6O@i2I2A!wr%IQ3nQ3tQ40g01V^S5x!wL$RQ1>Q3sO2S5y!s1$j!wr$>g01W:!#dj%d!u&+p!#rU/!#zK$p+01R!#i'_!#7]9g01XSS5z!s1%Y<!s-&]!#@['{Q!#6`$n!#KQ3!#6Q'!#BJD!#3EFK!#ULa[!t4BX!#A?:!sw`!#Kv'!#APR!}[-!#T4$f2O3S5|Q1@Q4\Q1Df!#SS%Q1@Q5CQ5P!#@|B!{l/Q5wp+01jf!yU$fO5!{K-!#`v[!z<]!#fo8Q!#f`+!#QXU!#eI-!#dt>!wA-@S5}!#dg+5Bf1O2Q!#dV6S5~f0Q1z!#D?+w!#dYh!va@!#L|:!#c/$!#xB$S6!#FC,g!#c/4i!sL&1!#c2162!#Me7!~u;Q5Z!~Q7S6!#B#,t!~Tf!#=h'!~TC!#_CJ5@!#Kt/S64!#KwW!#Pt/|Q!#^&$5D!#K:KS65f0!#K#/!#]o+0O2S66!yq,afz!#Tk/!#K/k!#8~e!y+3z!s+${!#]:+!#8b;>!y4aX!y4$!#6[&S6!y7,67!x>IQ!#6\-0f1O3Q5|!w|5f0Q61Q4L!#>K$!~CfO<Q3cg01Z;!$19768O6Q3nQ3uQ3~Q41Q2bQ2e!$%'+2eO!$${&23O2S69!$$nA2eQ23!$UH&!sX$:!$$n~!$$nN!t]%;!~A+!#zG969!$+hpeQ!$+`'3!$&B$6<!vc:!vZ$6:!$+S%!$+H~!$+HD6;Q3KQ!$+=D6<!$+=jQ4AQ4C!$'a&e!$'a&O2Q!$'Y-!$=L33k!$'O+O!#jH^!vNa4;Q4OQ4!yuD1A!u1$JO!$3gg!uf`5}Q5~f0Q20!vu+ft!#|s~!#|s%!#e>T!#6<&>Q63!#e;7!s1$!wv&f3!#X{&s!#Xq0O4!#>bf!#XH$pO2S6=!#8_'>!#JFZ!#f^S6=O3O3S6?!#fK:!#?JXQ!#>a$|!$s0+Q66!y,,^fw!#>Ty5FQ!#b80!#Ti'!%7G1Q3r!#a|3V!#a|r!#?K5!#at35]O3Q5_O3!#?V&!sX%5\!#`p=!#`Q,5d!z_,RQ1>f6O2S6@f6!ziQ!#[}95i!#7}A?!#`5/!#FiD!{AE!#]bb!#GJ$!#]T'!#\t$!{&VG!s+$Hi2J4__x6!s4$J!xO65XQ5q!#lV+r!#\k$!#\T+f6O3Q!#\105oO2S6AQ5uO2Q!#[ZV!s+$Jf0!|m-!#[jCkO2!}7,9fY!#DB$!|d%4!|pAi2K7__sat1!#9Z$K!}%1!#[r+L2A!sq%LQ3nQ3vQ3}!#D4&g!#D4,gO!$F1-2!$s8,6BO1S6CO2S6D!#DIBgQ6C!#DI%!sX%E!#DI~!#DIN!t]%F!#@zCD!#DIpg!#DI'6C!#DI%G!vc:!vZ$6E!#DI~!#DILF!#DIIG!#DIxg!#DI+g01[Q!#DK+!$ZA7!#DM+K!$V&$!sS?O6e!#B2h:!t/+fl!#B2g2!thD!#B6X!#^ElZ!#@ZI!#NM%8O2O3S6H!#@W:!zBAH!#~F1!#_WF!#_T'f1!#8N'28O2S6I!#~%'!$8w%28O2!$BR2!$EM+26!xL,o!xL0!#AOl!#A:%!t5&g01\bO2S6J!td$eQ5!$Pf&3dO2e!#Aw+5IQ5S!sc&3!#3H$UO1S6KO2S6L!sc'!#8P$!#BU56J!#B?/X!#B?o!$Dd%1]jS6M!#B5&]!#Z]%!#}P'm!#B@$4p!wW$!#Bm2]Q!#}G+6N!#aC-O!#BT9sO4S6P!#B-Y!{8GuQ4y!#vJ1!z{G!#ks,!#zC|!#}#I5KQ3K!#d-+!t`-!v6W!uV&!v<'5LO3S6Q!tWH!s[%6Q!#z=4!$1cWGQ!#D$11AQ56f0!{H%6If!%87+CQ1Df3!#xq$!#D&+2!~h%6A!#xm'6A!#Tl$2O2!#eTGG!#x^>!#3K&9!#Cc$!#My-!~~;Ki2M!#Cc%!ux%M!#3=/!}}+3d!u[&L!}}0!~[+O>i2N2A!t5%NQ3nQ3wQ3|!#D,&iQ2cQ2jQ2mQ2t!#?RTR!s}$!#ALWi!#^o+l!#AL%R!#AL9!%8m$s!#AL~!#ALK3L!#ALIR!#ALxi!#^o,3bQ1=Q2LQ1=!$r}/fQ1^Q5GO!$rb,`O2S6SO3!%_Y-!%~670O2S6T!%sc%!s3$UO7i2O1!%9q$OQ5x!%FE+aO1!tJ+!tG%!t,=6TQ6UO7!sl%p+01GQ2LfLO6!se,e!se>2M!$sl%2LO2S6VO7!#af+f!s^A6VQ5GQ6Sf0!$f?2bO1O2S6WO1S6!~i%BQ2>Q!s7%YO2S6Z!yz&!#ue$!$p,$S6[Q!#ue'a!#ue4c!$Yn66\!z`<60Q62Q!$cWTQ6XQ!to+6[Q!t1D!#F@7N!v[,fh!#FAg!teA!#yg@!#yA&]!w$,i!w$5k!w$8^!#b3>!~S3!$Pw[5?!#`ZJuO3S6_Q3K!#Fv753!$O?N!$O'-f!$b[$_f0f!z}$`!#FT2!$4y,!#XA$!#F`7A!#Ff+JQ2M!xu-kO4!xu-!#Fjl!zn`AQ!$Pl,l!$Pl5l!#z|+!$dS$!$Plf!$PiJbO2O2S6a!$Pi+6b!w=&012F!{zZ6]Q!{<7Q5OQ!$J80oO!$J84o!v-,|!|C$!$J8x!$J5%6SO2S6cQ!$J0'`O2S6d!#KD7!%rX0!$J%+2M!zl$6a!#@a%b!sM,!#Ka,!y\S!#aN1!#K0'5`!#fV$!#Jp/!$GEC!#eh[_!#eh:5n!#d2Z!uQ3!#cy'6`!#cr&!$A1&4O2S6eQ1Df4f5!#Fz,58Q1_f4Q5rO2S6f!#F}+f!#F}Q!#d/$!#G'2j!|9,!#3h/:p+01f!zO0!#Fu%!s+$Mi2P!#F{%!v#%Pi2Q!s7&!#:@$Qi2R!s7&!se%R!zR06cQ6d!#d&$S2Zi!s<$S!#@C+fLO6Q3lei2T2A!{X%TQ3nQ3xQ3{!#GA&h!#dH,h!#dH/kO1S6gO2S6h!#d;BhQ6g!#d;&!sX$i!#d;~!#d;O!t]$j!#FFCh!#d;ph!#d;+g!#Im%k!vc:!vZ$6i!#d;~!#d;Lj!#ImIk!#Imxh!$%^8!&'X,!#Fv14G!x_$T!$GB$^V!%P9$1_6!#:L$1Q1BO4i2U1ipB012U!#dm+CQ!%%_`!#E1+G!tn,!#E1i!$#X|!#8k1!#\u%^Q4o!$8~<!$Z5/!s+/sf5!$z>,!s2/!$zV0!sa55b!sa<5!$%615!#y`+5!#yK0O!$%8a!$W^$!$%8$qO2S6!#w\&S6m!#]ZB!#_0H6lO3Q4v!s7'!t9%6O2!$hf,5O1!#g`$n!tK+o!$&]Z!$hY87O6S6p!#IDI6nO3S6q!#i<:!${/$!#=_Z!#IZ3!s%'6e!%ok'f2!$Wf$_!#]T$S6!$X%$f!$zp,_!#=s'!#J/+5t!$D-6!#zhH@f0Q2=!%n;%oO1Q2E!%n95oO!%qD%!~J+RfVfk!#za/!$+w~!$+w'!#5c,!#E&+6YO!$+}1!&:y,!$+~m!#3F7!$fq%gO2S6sQ5a!$+y0!sM+6s!#id+!$,4=!s+56@f8!#3$,4!#3oM!$,k$7O2!sh0!#3v-3!#3v18!s`08!s`1!$-L~Q!},%!$-LN!#4UC!#3R,!$cO$!}q`Ji2V4__x!#]t$Vi2W4__x8!s4$WQ!yC;!$,x01_!$bw&!#I2&AQ1B!&bT$!~a'3!&c@$_f7f8O2!$ca-6O2Q1Df6f7O!#iO/4!#Uc-!~z&_f6Q1aO2S6t!#If+t!#If$4!#If5!$-{O!s+$V!s+$Wf0!#3B%j!#3B'!#jA:!#3Z1j!#3Z39fMfQp+01eO<!w^$4!#3/9!#J`%!s+$P!#3A0!$/7&Q3mei2X2A!#4#$XQ3nQ3yQ3zg01`P!t3$p!%YZ$oQ3!%UB$f}!#ER_!#Wd0j!#Wd5!#M@+fw!#M3$!#Wdx3d!#WI'!#WF-!$['X!#ZE1!#WF<mO!#WF4m!uh,!ux$i!#WF~Q3pO2S6u!#WF+^O2S6v!#WF0g01alS6w!%gF%aO1!vN-!~g%!}A%!},$3d!#sh$Df0Q6LO2O2g01c5p!%fc$g01dNS6!%[g$AQ5G!#`;$yQ1Df1Q1_Q5GQ!#}E$zO2S6{O2Q1@Q!sF11JO2S6|!#\J$}g01e5S6~Q6yQ6{!sQ3>f!%DA$=Q1JO1S70O2S7!&+?$e^S72Q6yO1Q2n!#4-&D!sY0D!s=&7!uF$1f0O2O1i2Y1y!sH$Y!sN%S73f1f1!#R/$f1O2Q6zQ71g01f<!#5:6_!t20!s19_!sS&!sz$g01f!%h+$>g01gEQ1_!t[&4O2i2Z1m!s]$Z!wQ&5GQ5G!#Se%5GO2Q6KQ70g01gi!#P_%!t&&!s%$!tO92o!$W-&!{}&!sI'UQ1JQ43O<OBS74O<O6f0O4Q6}!#m\2cO1O2S75O1S7!&T<$BQ2>Q75!s>%7!#mY/!%TL$S78!|',b!#iW4d!#iW679!#3x<!#LP0!%3<&!%-93!#@0&!$&v/m!$&v2^!$&v<^Q!%=667:!#@;9!#>z&!$N:45bO4O4f4!#L3&=!#@L-!#?0D!$%aW!#K3,6BO2S7;!%$9227O2S7<O3O3S7=!$'E/!t&BuQ3K!t0&7=Q4;O3O!$'}~!$'}$7<!tkH7<!%#?1!$'}B5N!s@;6p!s@;!#M{98O6!sX<!unV7;!w[[;Q5h!w[/!t~:9O6O7!s$&!#DCZ!%8J%i2[4__p!sR%[i2\4__p!%%6$\!}V<!#8|%D!#9Q+5Q!#fI&!#f?&!%5>%Xf6Q5Xf7Q5Xf8Q5X!sb%!sF%Q1D!#Ox%Q55O!sW$f9!s-%!#fNM!%9=%!s+$[!s+$\f0!t8+!$K=+=!t?%=Q1~!#EU'!sH$!&co&!sH,24!sH1!$/B'!sH,9O!#i1+!#D/+!t2,!#OP-!#Df1nO!&Bu'!s$'!t6'O!tz4v!sE,p,1S!s@-r!s_-3]!s?,!&0i'!$LM$!&e'$!vq%!#@_/!#@w+f=f;!#@k$!#@/$!#CU_i2]3Hx!#b>$]O3i2^2Hx!yf$^!#:S%!#@I'`O1Q3oQ6KO3eQ6uQ6vO6!%&ih1>Q!%Y\+!#7d+!$_D:!s6'!#87'b!#870!#8;F!#\dhX!#\d2uQ5KO3S7>!#3S'!$E%F4XQ4OQ!s[+!$9dc1C!#OF+1!%MU$_!%D1$O3Q1Af2Q6r!$98K!#N,$k!#ZI:k!|,%fNfR!#J}t9!#Fh'g01hNS7?Q18f0O2S7@!|O$Q7@!#F'%2>f!|H+!&,O/g!&,O9!vV$F!t2,3dQ!s{-!#HK$f2f1fCf1Q!#HB,Q!tS%1O2S7AO2S7B!sY$AQ6zO2S7C!~D%!s<,!#H9$7DQ6~Q7BQ7C!sB,71O2Q72Q7B!#Gm?73!sS$A!#E'%7A!#GK&Q!#Dr,7DQ76Q!#DH'78Q!#CbN!yU0!#CV%NQ!#Bb/!$FGD!#?[W|!#<kY4|!#AHg!%A7I!%5EL!~GF!udP5M!tI+!~ve!#:U$_f0!%Y;$7E!%oR$!#OY%7E!&LM%O!#>Y/!%6<'1A!#3K$Q1Df3Q5pO!$E]K!#:i%!%+2'!|Q%=O2!#T^+!#:q%!#3Ie!s+$]O!#e`&!#:f'!#:P$O;Q!&8{$!&8n+F!s5$g!&ka0!$#]-!s=-!s]$!&bq<a!&_'64G!#6C%aO!&[]:!s@%!&Y=$4GO!#?R,!u<&>f|Q5yQ!%%l$ze!#;,&!#;3%!s@'!&=F$!&2T&!&2G16ei2_3HGR!sw$_i2`3_H!t+%`!#Rp$n20110!s#$12!s/&i2a1!#bp$ai2b3_H!%v7$b!sX=!sS'c3_H!s3%c!sSEd2_!t4%d!sR?2!sR$e2M!#xG$ei2f3Hol!s_$fi2g3Hao!s3$g!sl+0!t@;h4Eout!s4$h!sTEi3Ei!%_u$i!sSEj2Lh!s2$j!uoEk2Lp!s2$k!sREl2Lw!s2$l!vCEm3HIN!sS$mi2n4HOUT!s4$n!u5Eo5Hstr!#Xe$o!tdEp3HP!#3t$p!sSEq3HHD!s3$q!sSEr3HPV!s3$r!sSEs2HW!s2$s!sREt2HS!s2$t!sREu3Hs!wh%u!w<Ev2HC!sR$vi2w2HM!s2$w!w9Ex2Z!zw%x!sRC!s+$S!sxEy2Zs!s2$y!sREz2C!zn%z!sRE{2C!v+%{!vYE|2C!zn%|!vXE}2Ev!sR$}i2~2H!$+q$~i302HRpB0130i312v'!s2$1i321!sU$3!#4o$Ui332s!~+$33i342hd!s2$4i352p!sP%5i361!t^$3!$wI$Zi372m1!s8$7o").
Qed.

Lemma RZ_st_head : forall m1 m w pv hd st i v v',
  RZ m1 m w pv hd st -> 0 <= i < hs -> v' mod 2 ^ 16 = v mod 2 ^ 16 ->
  RZ m1 (wbytes m (zw (HD + 2 * i)) (Z_to_le_bytes 2 v)) w pv (arr_set hd i v') st.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflSlow6_1p ()) [] "#'Z9p%1p%2p%3p%4p%5p%6p%7p'2p'3g013cS10g014FS11g005_S12Q!s%1g006iS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g014dQ10Q11Q15!sE%:O1S1;pB1000S1<Q1<g015FS1=Q!s%$g016Tg0!sD$>Q!s%$g017lS1?f8f7f6f5f4f3O6g004JS1@g004eS1Ag007kS1Bf3O2S1Cg008fS1Df3g00>MS1Ep,2dsO1O2O2g00aGS1F!t'%9AS1Gf2g007NS1Hg005AS1I!ud$!u\&JQ1IQ16O1S1KO2S1LO2Q1Gf3Q1LO2O3f2Q1?f;f:f9!ts%O6Q1@g019aS1Mg01:dS1Nf;g009BS1Op,1pO1!sz$3O1g00PRS1Pg00P3S1Q!s8$K7S1RQ1>f:O2g01;kS1S!s5&O7Q1@Q1MQ!sy&<AS1T!sy'JQ1P!s%$Q!u0%UQ!sm%9O2Q!sh%9!sh5=GS1V!sh-!s['8!s[+8!s[&g01==S1W!s`'BVS1X!s`%p,2zpp,1Sf7!uu'>HS1Y!sQ$!sC$f7O4!s?%?QS1Z!s<,3!s<%@cS1[f<f;f7O3g01B<S1\!vs'O4O2!s$,Q1?f=g01CRS1]f<g01DTS1^g008IS1_Q!uE'g00:JS1`Q1Jf7O2S1aO2O1g01EXS1bQ1Uf6!x/$;f:g01FUS1c!vB$f7f5O4f8O6f0!vG&=Q!x#3!w-'!vL&<O2S1d!vO&!s3$e!w//>Q!wl0UQ1dQ!sH4!wL7;!wL+;!x%+W!sV&!wB4:!wB$Q!w=%>!w#%:!w=$Q1Z!s7,3!s7$[f?f>!s4%\f=!w@$:!w-3!tk'?!u54!tk$=!tk+=!yn1?!uC4!ue-W!sH&!u54;!u5/?!t|%;!u5+!s7+!u5'@f?!s4%\f>!u7%!u5/Q1?fAQ1]f@Q1^Q!y+-Q!y#%;!sM$1Q!xw%:!xw$?f>Q!xr%=f;f9O4f<!xr-A!u{9?O2S1f!u~&!s3$g!v%/B!v%4fQ!sH+W!sH&!v%4>!v%/B!up%>!v%+!s7+!v%'CfB!s4%\fA!v6$>!v%1!t['C!y{9@!x6+@!y{1C!ti6?!ti/C!tX%?!ti+!s7+!ti'DfC!s4%\fB!tk%!ti,Q1?fEQ1]fD!wj9?!wj0>!wj$CfB!wj&Af?f=O4f@!wj-E!uW9B!uW+B!uW1F!uW6B!uW/F!uF%B!uW+!s7+!uW'GfF!s4%\fE!ud$B!uW/!t7'G!t76C!t7/G!s~%C!t7+!s7+!t7'HfG!s4%\fF!t9%!t7'Q1?fIQ1]fH!vf9C!vf0B!vf$GfF!vf&EfCfAO4fD!vf%!t}$I!t}6E!t}/J!tl%F!t}+!s7+!t}'KfJ!s4%\fI!u2$F!t},!sl'K!s[%G!sl+!s7+!sl'LfK!s4%\fJ!sn%!sl%Q1?fMQ1]fL!ui9G!ui0F!ui$KfJ!ui&IfGfEO4fH!ui%!tZ$M!tI%I!tZ+N!s7%J!tZ+OfN!s4%\fM!tg$J!tZ'!sV$O!sV%K!sV+PfO!s4%\fN!sX%O4!u0%QQ1]fP!u09K!u00J!u0$OfN!u0&MfKfIO4fL!u0%ZfQ!tD%M!tD+SfRfN!tD%Q!tQ$N!tD%!sC$TfSfO!sC%R!sE%O4Q1?fUQ1]fT!t_9O!t_0N!t_$SfR!t_&QfOfMO4fP!t_%[fVfUfQ!t1%U!t>$RO4g002k!tQ$@Q1AQ!#B>%!#E&,DS1h!s4$h!#BX-iO1S1jO1!s$,S1kp,2spO2Q1A!s0$Q1HQ!#C%%h!s%1!sk&l!s`'mO1S1nO2S1oO2O2S1p!t`-Bp,1S!s|$Q1_p,1S!ts2Q!tn0!t/%!tm$qO1S1r!tr/!s$&2S1sQ!t9't!t9'DQ1B!#?2'O2S1u!tA%!#?F,`Q1Jg00:gS1v!#F6'S1wO2S1x!sx$S1yO2S1z!u6/!#:;'O2S1{!s{'!#:O'!sd$|!sd&}O2S1~!sd1V!sd+20!sd'!xv0Q!#Gl/!sp%2!sV$2!sp/g00?jS23!su'!sr&!s7'Q1`g00A7!sq&!w+$4O1S2!|X$S25!vQ'26!tn1X!tn,7!tn'!s:&!wq4lO1S28!yJ+29O2S2:!u%&;O2S2<!u%2C\S2=!|X$!t1%>!u,'!s;'Q1_g00DbS2?g00EBS2@Q1>g00EbS2Ag00G=S2B!v?'!sj$CO1S2Dg00HUS2EQ!sD-S2FO2S2G!ve+HO2S2I!t_/J2S2J!t_-K!yQ$_Q!s;+!#:x$g00LIS2L!t+1MO2S2N!t++OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2W!#3,%pQ2WQ1?fZQ1]fY!~s9T!~s0S!~s$XfW!~s&VfTfRO4fU!~s%!sw%@Q1tQ2VQ1?f^Q1]f]!t$9X!t$0W!t$$\f[!t$&ZfXfVO4fY!t$%!sw%@Q1zQ2UQ1?fbQ1]fa!t$9\!t$0[!t$$`f_!t$&^f\fZO4f]!t$%!sw%@Q1~Q2TQ1?ffQ1]fe!t$9`!t$0_!t$$dfc!t$&bf`f^O4fa!t$%!sw%@Q22Q2SQ1?fjQ1]fi!t$9d!t$0c!t$$hfg!t$&ffdfbO4fe!t$$!sw&@Q26Q2RQ1?fnQ1]fm!t$9h!t$0g!t$$lfk!t$&jfhffO4fi!t$%!sw%@Q2<Q2QQ1?frQ1]fq!t$9l!t$0k!t$$pfo!t$&nflfjO4fm!t$%!sw%@Q2IQ2PQ1?fvQ1]fu!t$9p!t$0o!t$$tfs!t$&rfpfnO4fq!t$%IQ2PfQQ1\fwfvfuft!#=p%FQ1>!#DF%xO2Q1w!#<%%!s>-wO2Q!#6{+!sE4vO2!#5d,!sE+=Q2LfuO1Q2M!sZ0_Q2?Q2@Q1>Q2AfuO1O2O1S2XQ2E!s4%Q2!#A#&AQ1B!s=,1AQ2DQ2!{x%!s$&Q1?f{Q1]fz!vA9u!vA0t!vA$yfx!vA&wfufsO4fv!zI%!uJ-zO2S2Y!v+22Y!u}?y!u}>x!u}Cx!u}'ZQ2E!s4%!u}5x!u}/Z!u}1!tZ1{!wx;2Y!tr<y!trCy!tr'[Q2E!s4%!tr5y!tr/[!wo0p+01@Q1]f~!wr9y!wr0x!wr$}f|!wr&{fyfwO4fz!wr4}O2S2\!uf:\!uf<|!ufC|!uf']Q2E!s4%!uf5|!uf/]!wX=~!y4>}!tXC}!tX'^Q2E!s4%!tX5}!tX/^!w>2DQ1]p+01C!wA9}!wA0|O2O3p+01Bp+01A!wG%!x+$f}f{O4f~!wJ3!sN$!uX=!sE%!u[A!sJ&!u^%_Q2E!s7+!ua4!s@,!ud&_!w<3!tC'B!tCFB!tC'`!t%&B!tC<B!tC/`!w#0H!w#&G!w#8!sc%!w&-!vO&!w,%Fp+01E!w,,Dp!wB'@O4p+01C!w6+!uO'D!uOFE!uO'a!u5&E!uO<E!uO/a!{$4!t%4F!t%'b!sg&F!t%<F!t%/b!vP-L!vP&K!vP<F!vP3E!vP'!sE$I!vP,Hp!ve'D!vP%G!z`/!u54H!u5%!tp&H!u2<I!u2/!si1!sA$O1!vG+!s\-J!s\=J!s\'!uz&P!uz&O!uz<J!uz3I!uz'Np+01M!uz,!y-$!sZ$H!uz%K!uz%!th-L!th=M!th'g01Gg!#jX&UO1S2cO1S2dg00Q1S2eg00Q\S2fQ2d!sL'!s%$2dO1S2gO1S2hO1S2iO1S2jO2S2kQ1DQ24Q1IQ15O1S2lO2S2mg00R4S2ng00RYS2o!tZ$fQ2?Q1Dg00S8S2pQ2dQ24g00SZS2q!sH$4O2S2rQ2jQ2lQ!s:&!sw$sO<S2tg00T4S2u!uS0NO1O2S2vO1!v,'?Q2v!xe%uQ!#Ka$w!sA'DO2S2xg01IBS2y!w'&L!vV%!}L%M!s3'!s>$S2z!s4'G!x:&LO2O2!#r7$!s+%g00TYS2{Q1JQ1nO2S2|!#R[&JO2S2}!sh'nO2!s?'o!si'S2~!s/&3!x='!s\$31g00UAS32g00U]S33!t,%f1O3pB0000i202HapB0120S34Q31Q3!u1+o!tq-!sF$5Q!to&KO2S36Q!td,K!td,L!td+37!s/'8!t#&!tO&K!tO,!tI'9!sH&2z!tA1:Q!w$%S!w$2SO2Q!vu2U!vu6f2Q2qg00VAg00Vg!v8'O2Q2}eS3;O1S3<Q37f5Q!s3%=Q2~g00WHS3>g00WhS3?O1g00XTS3@Q!s3&Y4S3AQ1>!s3%RS3B!s3'Z0S3Cg00ZTS3D!s;'[?S3Eg00[^S3FQ3Fg00\>S3Gg00\^S3H!#QO$]IS3I!{$+3Jg00]lS3KQ!s<&lO2S3LO4g00^SS3MO7g00_3Q!t6&Q3GO2S3Ng00_Uf!up+`GS3Og00`gS3PO2Q1FQ!s6$aaf0f2O2Q3PO3dg00bMQ1>Q1Bf1O3O4S3Qi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q2mf0i247__arith!s<$4i256__sat6!s6$5i26!s6%4!s6$6S3Ri27!s9%2!s9$7i28!s6%3!s6$8!sO%i29!s<%5!s6$9!su':!s<%7!s6$:i2;5cstr0!s5$;i2<4cstr!s4$<O4O2g01J3S3Sp,3memg01K7!um$>g00d3S3Tg00dO!s9%O2S3UQ2dg01KTg00fCS3Vp,1Sp,2spp,1p!#fk%2dsO6g00gY!s_%!y}$BO4S3WO4S3XO3g01La!sC&3XO3O3flQ1[p+01T!{5$!~v$O3!#x&$M>S3Y!sB$O1Q1@p,3ROM!s6,g01NMS3Zg01OTS3!sl$PO1!{j$!sL%3Q1@Q3!s{$Tg00N;S3\!#a4%kO2S3]Q1kO3Q19g00MbS3^Q1FQ1;!v3%f0!zs$oWS3_Q1:O1S3`O3O1S3aQ!sP++01Vf1O1Q!sB%!||%i2=1x!}p$=!#A1/V!#:c%U!#:c;P!#:c2O!#:c&!v=%!#:c+R!sU$p+01N!#:c$QO6f0Q!vN%V!vN2W!s6$Q3ZQ!vD%S!vD%X!sB%!vD-WQ!v2,Q!u^2Y!u^4!uY1!t>-X!t>2T!t>%!tj$X!t>/X!t>>Z!t>>!vo&Z!vo&Y!vo<T!vo3S!vo'!us%!vo,Vp!w+'R!vo%UO6f0!uJ,Z!uJ2W!uJ%\p+01[!uJ/[!uJ>]!uJ@!t+-X!t+%!uT$\!t+/\!t+>^!t+<!vN&^!vN&]!vN<X!vN3W!vN'!u_%!vN,Zp!vc'V!vN%!#_A$!u8+Z!u8%_!tF$!u8/_!u8>a!u8>!sf'`!sf>b!sf:!uv&b!uv&a!uv<\!uv3[!uv'`!u2%!uv+^p!v3'Z!uv%!#a7$!tr%b!tr>e!tr:g01PjS3bQ!#P:-aO2S3c!s9$!#|{%!u9&e!u9<`O2O2S3d!u</_O2S3eO3S3f!$,hAp+01dO2S3g!#{@$!s6+h!$$+,Q3f!$$c7p+01cO2S3i!sc,!s6$j!sc3V!sc/f0!sU%!v{,bp!w8'^O4S3kO2O7S3l!sj$W!sj'!#y`2!vN%!#yc+Q3f!sB%!s>$4S3m!sA$Z!s>13S3n!s>$!zt$fQ3f!s>&Q!xL%d!u;$Q3k!sm&!#5E$!s$'i2>1zpB012>g01QHS3o!wm0d!wm<_!wm%p!wm/^O2S3qO3S3r!wm=3iQ!vn2r!wS<bO2!wP,b!vd%s!s`1!wP0Q3c!wQ3ap!}|']O4S3t!sk%u!wQ-r!wQ9`O6S3v!wT-r!w<+`O4S3w!wT'!s>/3S3x!wT,eQ3r!s>+y!wW&c!uB$Q3t!sp+zO2S3{O2S3|O2S3}O2S3~O2S40O2g00NXS41Q1UQ2dQ2eQ2f!s2%!#Hy%J!#E>$42Q2nQ!#Ms0Q2p!vl$J!#MU%1JO2S43!#N&$Q2rO<Q!#MV1`O1O2S44O1S45!#MY+44!s>%6Q2wQ2x!#IB%_!#M+$47!#IE+_!#IE4a!#IE5S48Q2|Q30Q34Q35Q36Q38Q39Q!#JF'e!t&&9!t&,e!t&5g!t&8:Q3<Q37Q3=Q2~Q3>Q3?O1Q!#Il%Q!#Ig%Q!#Ib%Q3C!#HH+EQ3F!s%$GQ3HQ1>!#I%%!vV%;Q3KQ3JO4Q3MO7Q3NQ3Q!#Gz$!#Gn$!#Ge%42f!#F4$!#G@$!#Fe$!#G\$7!#G/-!#F}-!#Fs$!#Fj$!#Fb&!xY&!#T'$2jO1S4<!xa%!#Sh%h!#y8$4=O1S4>O2S4?!xq9!x]'Q4<Q4>!xz&!sX%@O<Q45Q!xG+47Q!wa>49Q!v{pJQ!#M+'!t]%A!v{D?!v{iS4BO4g00blS4CQ3TQ3UQ1Ug00doQ!#J:=S4DQ3WO4!sX&2dQ!s7&S4EO2g01QcS4FQ!#ZP$e!#5Y=gQ3hQ3dQ3ep+01W!}=3a!|}%GO1S4H!}=-!s7$IO2S4J!}@0`!|<&K!|<,`!|<5b!|<8L!}@Bf!t&&M!t&,f!t&5h!sL&N!t,3O!}Ct!vj%O2S4Pg00o0S4QQ4P!yPC1A!wL,!sh'!yb7S4R!yeSS4SQ4HQ!wZ+4KQ!vt>4MQ!v31p-0!uT$!v91g00kaS4TQ1>f!uc$UQ!#WD+l?S4V!vH7g010\S4W!vd9!v{FBO2S4XQ3Kg00nMS4!#Rh$3O2S4Z!w%&g011@S4[!ss7f3O6S4\O7Q3_Q3F!x@C4XQ4QQ!t$+S4]O8!x0;i2?4__x1pB012?i2@4__p!s4%@!va&1!$3/%f0O2f!#d/%1B!v]%^!#F%,?!s+$@f0Q1y!}[+f|O3!x}5!xzS!xwB!#_^%IQ17O1S4_O2S4`!#_f+4_!#_f+HQ1J!s7$S4a!#_q'4b!s/'c!#_q/4_!#_q34d!#a</!sk,!#_y%4e!~K6!}}'f!~K,h!~K5j!#3O7g!{;,4bf8!#_o$4h!{H,!#Z>&h9S4iQ3?g00hYS4jg00iES4k!sD%inS4l!sR$UO2S4mQ!s?$Q!s:&!$TS%2S4n!s9'QO2S4oO3S4pO3S4qg00jWS4rO2!|b'O3S4s!|g/CS4t!s{$!|m$2O2S4uf1Q!s;&!sA-!{_$vf3!#4W&O4S4w!s5/O4!#4j'!}H9!{gB!|n%2!#5%'xg01S2S4yg0109S4z!sL$;!sO&4=O2O3S4{!#5D'!|t&!tJ:!~g:!}r:5O6S4|!u#@g00mGS4}!t[$ZQ4{O3Q4Qg01SYS4~!tz&11Q1m!w<$50!tw&!~oL!t$+!uo%PQ4xO3O3S51Q4QQ!t1,8O3S52!#3>&53O8!#3@<!#38&A4__x2!s4$Ai2B4__x!sB%B!#3L0!s%%FQ1>f!#{}&2O2S54O3Q1@f4!{r$_!sB+3O2S55O2S56!$<s&5!$<Y%f2!sJ$!#9f$f3!sB%8!}B1!#4C0A!s+$B!#4O+u!$$}+!#M,'22O2!#4f+fp+01@O!#4G$4i2C!#dx$!#4]$C!#4{WCi2D!sl%!sB%D!s+$!#59H!#;2B!w+,!~c$Q4j!~@'!~I&g01T<S59!s1&eQ!#HP&5:Q4nO3Q!~K$5;O3Q!~C25<!#??'!}{&uf1!}q-5=!}cC!|?;]!|B;4O6S5>!}@\!#;dFx!~K'4|!#<FQ!|[2;!|[+?!}M'!|DD!|<%!|-%i2E4__p!|P%ES5@!x<0!#{b&f0O2S5Af!#{v-!|N%Bf4!#=&&!|&%!|D%C!{sB@!s+$ES5Df0Q!$%i$k!$G{-Q21!s:&!#Ua%ftp+01g!{x'!{hX!#Ca&5EQ3bQ2oQ1U!s+$!$Gg$!#X^6a!~<%FQ2?f0O1O2S5G!~H$i2F1n!vR$FS5H!|LB4`Q4cQ4dQ!#=514fQ!#<O0Q!#<H&!#4d/!{h94vO4S5I!{c[|!#7ZP!#:K&!$PZ&2S5JO3S5KO3S5LQ4QQ!#8e6!#:`g6O6S5M!t}BxQ3KQ5J!#:8W5?Q4;O3!u;$2!|SW!#9a&!|Q&N!x/31@f!#Kr$_f0Q5!|>$oO!|Y%f5Q1Df2!#9f$O!|X&_Q5CQ1JO2!#9KK!|\'P!$+a&p+01nO2Q20!|d,!s:$!|_,wp+01jO7!|_-!#9OY!s+$!#9E/S5QQ2@Q1:Q3eO2S5Rg01UNS5S!#fy,5TO6S5U!}A/g012lS5V!}I'!$U]-!#ON&!#a|&e!#cr$Q5F!vT%5G!$VI,O!#4~$F!#:uS!wz,!s%'!#:o2lQ1>Q2gO2S5W!s:&59!s+$:Q4mO3S5X!#:k%Y!#:k%S5Z!sl3!sa+!su&dO2S5[!su4!sC%cO2S5\O3Q4nO3S5]O3S5^O3S5_!#;r1O3!#3/2!#Ft,4O2S5`f2!s;06O2S5af6!#<>-bO4!#G]+!sL$5O2S5c!#GW/5d!#GKCg00lcS5e!#;jU!#4':jO2S5fO3S5gO3S5h!}i$!#`K+!~IFJ!sz4iO2S5i!v[$!#Qm/5j!#4wD!#4BB4yQ5g!#IM`!#>QF!u?%!xO$k!u5+l!saA5kQ3KQ5i!#60'S5m!tq+!w{W!#IC%!w,45kO3S5!zx$o!wpOo!#7;'!wZ-pO7O8S5q!#7EPi2G4__x4!s4$Gi2H4__x5!s4$Hi2I4__x6!s4$!#X}$!s%1!#4<&f0!#J9%!{t$rO2!#AC$!#J0,J!|r%sO2S5t!#Ah$uO2S5v!#K>%!sL'!}'$!$Pi&AQ1Bf5O2Q1Df5f6!#?V$x!tD,3!#K3-!$aN$5yQ1_f5Q5wO2S5z!#9'+zQ1JO!#9B%{!#9/3!#95<G!s+$H!s+$If0!#Kc-!#92-i!#AW,!#7+&m!#K{-9fa!#7@$!#8r$4!#8~@i2J7__sat1!#`@$J!#97-Q5RQ5TO6O@i2K2A!xI%KQ3oQ3sQ40Q41Q2c!#pJ+!s2$!#Y]%I!$ig,5|!#pW$5}!#jd9cQ5|!#j[%5|O2!#pT-!#ja~!#ja@I!t]+!#n[G5}!#n[i4BO4Q!#jY'2c!#j#&Q4EO2Q!#iz-!#x$03iQ3j!#ip+!#dg_!vYa4;Q4QQ4;!vQC1A!u1$JO!#r6g!#gOtQ!#g@+!#R4U!#f%-!#eT>!#6$,@S5!#``'@Q5Af1O2Q!#e66S60f0Q1}!xr+fx!#e9~!#e9%!#MXTQ!#CG:5XQ4p!#Ve461!#Ar7!z<&f2Q4wO4!#Vw-!#aY`!#>Z$f!#>Z`!#O'B!#AW%!#`>R5?!#Ly/S62!#L|W!#__5f2O3S63Q!#_1$5C!#LNKS64f0Q1{!#^v61O2!zK,bf{!#Uy/!#L@kQ5EQ!#Ks0!#=:'!#5e,`Q1JQ3g!#K_3T!#K_{!#Jz=!#Jf'5[O3Q5]!#Fb$!#JPF5`f2!#Ic,65!#J/'5cf3Q5b!#jBF!#IpoqO2S66!#Ht&!#Ij+!#Hti66!}@J!#GKb!|i%!#G/'!#FO$!|mVG!#F<$!#F4<!#EK'f6O3Q!#E$05sO2S67Q5zO2Q!#DX~!#DX-lO2S68!}`,9f]!#D[M!s+$!#DP;L2A!#9z$LQ3oQ3uQ3~g01V^S6!{i$!tR$Q3tO2S6:!s1$l!vW$>g01W:!#@d%d!u&+p!$8o/^p!$F1&N!#DA_1!#:-8g01XSS6;!s1%Y<!s-&]!#_M&6<Q!#UR$!#:R4!}q+!#a<D!#:'FJ!#:'a]!t4BZ!#`1:!sw`!#jh'!#`BR!wW,63Q1@Q4^Q1Df!#r/%Q1@Q5BQ5O!#:=Bf!#_F,Q68p+01jfZp+01fO5!{?-!#AM[!z0^5~Q60f0Q21!#a'+s!#C3h!td@!#C3:!$#t$!$=5$S6=!#c/+g!$#t4i!sL&>!$#w16?!#CtA!#CN94v!#:p-!#CNrk!#CN~!#;\,5nO3S6@!#C\:!#C/XQ64f0!#gO/!#7[+oO2!yR,]fv!#B:y!#6Vd!#A:16;!s+$<!#yR+!#6:;=!xoaZQ4y!#43+S6A!wT,A!wRI!zz'FQ1>f0f1O3Q63!#3v4f0Q6>Q4!#T0$!}|gO<Q3cg01Z;!$M'76BO6Q3oQ3vQ3}Q41Q2dQ2h!$EW+2hO!$EO-2!#Yl+O1S6CO2S6D!$EQA2hQ6C!#Yt%!sX%E!$EQ~!$EQN!t]%F!#VFB6D!$INphQ!$IF&6C!$F}$6G!vc:!vZ$6E!$I6%!$I'~!$I'D6FQ3KQ!$HxD6G!vMi!#]=$4E!#]@&h!#]@&O2g01[Q!#]?+!$YE7!#]A+K!$UE$!sS?O6e!#]f_!#<t';!t/+fl!#<tg27e!#Y,w!#\zl\!#:vI!$u[%9O2O3S6H!#W\W!s]&!#}W+!#^4F!#^1'f1!#lT'29O2S6I!#}:'!$7~%29!#|~2!#^R'f0Q27!xL,o!xL0!#;ll1!%Ng/g01\bO2S6J!td$eQ5E!#Ax%3dO2e!#WP+5HQ5Q!sc&3dQ2?!%'_$6KO2S6L!sc'!#Mc$!#X-56J!#Wp/X!#Wpo!$Cy%1]jS6M!#W]&[!#=L%!#|a'o!#Wh$4r!wW$!#X=2[Q!#|X+6N!#`a-O!#X,3!#Wp$vO4S6P!#Wf}xQ5n!#tj1!z{G!#L:,!#x||!#{vI5JQ3K!#FX+!t`-!v6W!uV&!v<+KO3S6Q!tWH!s[%6Q!#x]4!$0tWGQ!z>/!{I%56f0O2S6R!{V$If!%7>+CQ1Df3!#vv$!#Y8+2!~k%67!#vy'67!#mc$2O2!#cWGGf0!#Y$<!#3N&9!#Cq$!#HA-!#3%:Ji2M!#vK%!u{%M!#3@/!~$+3d!u%%6L!~$0!~^+O>i2N2A!t5%NQ3oQ3wQ3|!#D,&jQ2eQ2kQ2mQ2t!#?UT!$Y;S!#AO+j!#AO'2l!#AO%S!#AO9!%8%$s!#AO~!#AOK3L!#AOIS!#AOxj!#AO+Q3bQ1=Q2MQ1=!$r+/fQ1^Q5FO!$qi,`O2S6TO3!%^`-!%}@7!|E$U!%rm%!s3$VO7i2O1!%9,$OQ69!%EL+aO1!tJ+!tG%!t,=6UQ6VO7!sl%p+01GQ2MfLO6!se,e!se>2N!$rP%2MO2S6WO7!#z]+f!s^A6WQ5FQ6Tf0!$eW2b!#_w$XO1S6Y!#<Z%2?Q!s7%ZO2S6[!yz&!#X8$!$oK$S6\!#X8+a!#X84c!$Y-66]!z`<6=Q6?Q!$boTQ6YQ!to+6\Q!t1D!#FC7O!v[,fh!#FDg!teA!#\:@!#[l&^!w$,i!w$5k!w$8_!#\7>!~S3!$P3[5>!#G%I4xO3S6`Q3K!#Fy753!$NSN!$N?-f!$/<$_f0f!z}$a!#FW2!$2~,!$AH$!#Fc7A!#Fi+KQ2N!xu-kO4!xu-!#Fml!zn`@Q!$P$,l!$P$5l!#]n+up+01h!$P$f!$O}JbO2O2S6b!$O}+6c!w=&012F!{zZ6^Q!{<7Q5NQ!$IO0o!$IO5o!v-,x!|C$!$IOx!$IL%6TO2S6dQ!$IG'`O2S6e!#KG7!%q_0!$I@+2N!zl$6b!#@a%c!sM,!#Kd,!y\S!#DL-!#b6-5^!#ax$!#Js:!$FOE!#G`:5j!#GcA`!#I-/!~t/q!#y/Z!u^35VQ5u!ve$a!~d&!$?C'4O2S6fQ1Df4f5!#G/,58Q1_f4Q5rO2S6g!#G2+g!#G2Q!s+$H!#G82j!|F,!#3u/:p+01f!z\0!#xl-Mi2P!#G0%!v#%Pi2Q!s7&!#:M$Qi2R!s7&!se%R!z_06dQ6e!#yM$S2Zi!s<$S!#@P+fLO6Q3mei2T2A!{e%TQ3oQ3xQ3{!#GN&i!#dU,i!#dU/lO1S6hO2S6i!#dKBiQ6h!#dK&!sX$j!#dK~!#dKO!t]$k!#FSCi!#dKpi!#dK+h!#Iz%l!vc:!vZ$6j!#dK~!#dKLk!#IzIl!#Izxi!#Iz,!$Bb,!&&l,!#G'14!xS$3T!$#q$^V!%OZ$1_6!#:Y$1Q1BO4i2U1ipB012U!#d}+CQ!%%+`!#E>+H!tn,!#E>i!$>_|!#8x1!#],%\Q4q!#s}<!#z:/!#zF05!#zF,!s2/!#z^0!sa55`!sa<5!$?t15!$74+!sM-!s$%!#ue`!$VO-rO2S6m!{]&S6n!$6f`!#\&&6mO3Q4y!s7'!t9%6O2!$h/,5O1!#gp$!$5~&S6p!#}1Z!$gz87O6S6q!#IQI6oO3S6r!#iL:!$zF$!$7h_@!zN66f!%o#'f2!$Ux$_!#]a$S6s!$zS$!$z/,_!#=s'!#J<+5y!$B>6!$8'H@f0Q2>!%mO%oO1Q2F!%mM5oO!%pX%!~J+RfVfk!$7y/!$B`~!$B`'!#5c,!#E7+6ZO!$Bf1!&:5,!$Bgm!#3F7!$f:%hO2S6tQ5_!#3Q&!$$w2t!#it+!$BuC!#34/af8!#3$,4!#3oM!$fS$7O2!sh0!#3v-3!#3v18!s`08!s`1!#3}H!#GbZr!#Gb:!t6:!#4UD!#3R,!$b#$!$B[`i2V4__x!#^%$Vi2W4__x8!s4$WQ!yC;!#H}'!$b6$_!$a1&!#I2&AQ1B!&ak$!~a'3!&bW$_f7f8O2!$as-6O2Q1Df6f7O!#i\/4!#Up-!~z&_f6Q1aO2S6u!#If+u!#If$4!#If5!#39NI!s+$V!s+$Wf0!#3B%j!#3B'!#jN:!#3Z1j!#3Z39fMfQp+01eO<!w^$4!#3/9!#J`%!s+$P!#3A0!$DZ&Q3nei2X2A!#4#$XQ3oQ3yQ3zg01`P!t3$p+01dQ3pQ3qp+01`f}!$<t`!#Wq/j!#Wq5!#M@+fs!#M3$!#Wqx3d!#WV'!#WS-!$=cX!#ZR1!#WS<m!#WS5m!uh,v!x|$!#WS~Q3qO2S6v!#WS+^O2S6w!#WS0g01alS6x!%fg%aO1!vN-!~g%!}A%!},$3df0!},%0Q6LO2O2g01c5p!%f+$g01dNS6y!sS&5F!#`H$zQ1Df1Q1_Q5FQ!#}U${O2S6|!#T\$!sF11JO2S6}!#\W$~g01e5S70Q6zQ6|!sQ3>f!%Cf$=Q1JO1S71O2S7!tb%e^S73Q6zO1Q2n!#4-&D!sY0D!s=&73!$G#$0O2O1i2Y1y!sH$Y!sN%S74f1f1!#R/$f1O2Q6{Q72g01f<!#5:6_!t20!s19_!sS&!sz$g01f!%gM$>g01gEQ1_!t[&4O2i2Z1m!s]$Z!wQ&5!s%$!$l$%FO2Q6KQ71g01gi!#P_%!t&&?Q2?!tO:2o!&+q&!{}&!sI'UQ1JQ43O<OBS75O<O6f0O4Q6~!#mi2cO!w2$6O1S7!%^0%Q2?Q76!s>%8!#mf/!%Sq$S7!%]U,b!#id4d!#id67:!#3x<!#LP0!%2]&!s%+!w]0!#?d$!$'1/o!$'12\!$'1<\Q!%<P67;!#@>@v!#@+/1!#?B14Q5`O4O4f4!s?44u!#?@F!$&%W!#KC-lO2S7<!$\a228O2S7=O3O3S7>!$'e/!t&BxQ3K!t0&7>Q4;O3O!$+E~!$+E$7=!tkH7=!tk$!uo%5O2S7?O!$+PJ5M!s@;6q!s@;!#N>98O6!sXR9!sX>!vSV7<!x@[!y?-7?O3!xK/!u1::O6O7!s$+!#EEZ!%8m%i2[4__p!sR%[i2\4__p!%$h$\i2]4__p!%$h$]!~f?1@Q6R!#:]$1_Q56!&5O%!#:#%!#gS%!%Ka$7@Q5Vf6Q5Vf7Q5Vf8Q5Vf9Q5!&[q$Af3!%%>$Df!$/w$O2f:O!%sP'!#DqK!%9x%!s+$[!s+$\!s+$]f0!t9+!&c~'!&{r$Df=Q2!#iG+!#G5$X!sH4:O!#j++!#E&+!sF+!#PK/!#Ea1nO!&C+'O!#js/T!t431|!sE/O!sE4x!sE,p,1S!s@-s!s_-3]!s?,!&1J'!$Mr$7!&d7$!vr$!#Aw$!$T[+!#B%&=f;!#B'$!#A5$!#Dm_i2^3Hx!#cV$^O3i2_2Hx!yn$_!#;k%!#Aa'`O1Q3pQ6KO3eQ6vQ6wO6!$dXh1>Q!%ZA+!#9D&u!#9833!#9/4!#S%$`!#9o-!#Q]H!#]|hZ!#]|2xQ5JO3S7!#gk+!$FQF4ZQ4QQ!s[+!$;4c1C!#P^+1!%N6$_!%Dj$O3Q1Af2Q6s!$:]K!#OE$k!#[a:k!|J%fNfR!#L=t9!#H$'g01hNS7BQ18f0O2S7C!|O$Q7C!#GC%2?f!|H+!&-0/g!&-09!vV$F!t2,3dQ!s{-!#Ic$f2f1fCf1Q!#IZ,Q!tS%1O2S7DO2S7E!sY$DQ6{O2S7F!~D%!s<,!#IQ$7GQ70Q7EQ7F!sB,72O2Q73Q7E!#I,?74!sS$D!#FC%7D!#Hc&Q!#F2,7GQ77Q!#E`'79Q!#DzN!yU0!#Dk%NQ!#Cw/!$GoD!#=6V!$ck$!#=6U6@!#BPg!%A5I!$o4L!~GF!udP5L!tI+!~ve!#:U$_f0!%Yt$7H!%p7$!#Pq%7H!#>]+7!&x8%!#3=$Q1Df3Q5tO!$FtK!#:[2!|C%=O!$h5,!#:c%!#3;e!s+$^O!#fj&!#:X'!#:B$O;Q!&9N$!&9A+F!s5$g!&l#13i!&gD7!$%#-!s=,!$@{-!&_I34I!#65%aO!&[{:!s@%!&Y[$4I!#?_&!#>8%B012>f|Q6:Q!$eu$ze!#:w&!#:}%!s@'!&=q$!&31&!&2|16ei2`3HGR!sw$`i2a3_H!t+%a!#Sz$n20110!s#$12!s/&i2b1!#cz$bi2c3_H!%vf$c!sX=!sS'd3_H!s3%d!sSEe2_!t4%e!sR?2!sR$f2M!y7%fi2g3Ho!$}m$gi2h3Hao!s3$h!sl+0!t@;i4Eout!s4$i!sTEj3Ei!%`H$j!sSEk2Lh!s2$k!uoEl2Lp!s2$l!sREm2Lw!s2$m!vCEn3HIN!sS$ni2o4HOUT!s4$o!u5Ep5Hstr!#Yo$p!tdEq3HP!#3f$q!sSEr3HHD!s3$r!sSEs3HPV!s3$s!sSEt2HW!s2$t!sREu2HS!s2$u!sREv3Hs!wh%v!w<Ew2HC!sR$wi2x2HM!s2$x!w9Ey2Z!zw%y!sRC!s+$S!sxEz2Zs!s2$z!sRE{2C!zn%{!sRE|2C!v+%|!vYE}2C!zn%}!vXE~2Ev!sR$~i302HipB0130i312HR!s2$1i322v'!s2$2i331!sU$3!#;2$Ui342s!~+$34i352hd!s2$5i362p!sP%6i371!t^$3!#qm$Zi382m1!s8$8o").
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
