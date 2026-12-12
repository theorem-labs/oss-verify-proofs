(* mmap-port (Part D, unit E, E15 W4,           ): the P twin of NAME_STATE in        's              (W2) on the dsl
   PLAIN image (D6P), on W1's P record facts (D6P/Defl6x_1p: gzx_cells / gzx_apart) and Defl6w_4p's kit:
   - the plain build inlines flush_pending in the name loop: [nfa_blk] +0xa4c -> _tr_flush_bits (s2 := strm->state),
     [nfc_blk] +0xa58 -> memcpy or back to +0x9cc (the length in s5, its zero-extension in s3), [nfd_blk] +0xa88 ->
     +0x9cc (the counters), [nm_flushp] all of it against the model's flush_pending (DeflKit6p's call_bits / call_mc /
     fp_finish, as Defl6_4p.call_fpn);
   - [nm_entryp] +0x9b8, [nm_headp] the loop head +0xa10, [call_crc_pbop] HCRC_UPDATE(beg)'s crc32 call, [nm_crcretp]
     +0xa40, [nm_fretp] +0x9cc, [nm_copyp] the byte copy +0x9e0, [nm_endp] +0xaec, [nm_end2p] +0xb14;
   - [nm_loopp] the loop against        's str_loopm, [name_blkp] NAME_STATE whole: from +0x9b8 to COMMENT's body
     +0xb2c or the early return +0xdf8, against        's gzx_name, with a0 = strm at both ends (              ).
   The model (HI, SI, str_loopm, gzx_name, gzx_name_eq and their lemmas) is        's text from D6U/Defl6x_2, verbatim
   over Defl6x_1p's nul_len / pb_put, until        's model-only file lands. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateSetters RefDeflateHdr4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Crc6p Defl6w_4p Defl6x_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_Defl6x_2np () := KReplay.lz_vm "#%-eC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z!tLh8GzHeader9gz_h!s0$!un>4list00C!tFU4D17b3D6P9DeflKit6p2DI!sod6Apip8DEFL_K6p!sui9!su$FR!sva8!sv$_1p5HREGS!vq25Logic2eq00C8!x3UPropExec4getrK!{/D!|D>1Z!|=/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC!|Vr:ds_pending!t%s9ds_gzhead!z,ex_1p9gzx_cells!svnapartC!~}n8gzh_nameK!#5jB1!{Q83and00C56Stdlib6ZArith6BinInt1Z2le!zb@1!y7wgzindex!tc<6of_nat!w]i7nul_len!t<<3add!sC=mul!uys>ds_lit_bufsize!wb>t!tf=pow!v^=modulo!~~Y6MemRel4cell!wH[2DP5DPImg5psegs!zy<3nat!#5]3!sE21!|\ttex!vw>opp!t@uime!s{o6gzh_os!syo=gzh_extra!|;$!uxshcrc!~-jgzx_buf!tqo9!us+!y-<4land!u8nstr!u8o;gzh_comment!#A%9x00I!#A%T6CatSim6msteps!#Alamks!#7|_6Segs6p7s6p_romC<!sq]:!wU&2np3FXG4Walk:nm_copy_pc!#8Br8put_byte!t#s;set!#<?'!t&e9!t&&Gz7buf_get!#KZ<bool00!#9\X9!#E\$Tac6reg_inK!#Li@2!sFB1K!tuA2C4!~7&5Lists4List2In!uT=prod00K!sFA1!~pi:gzx_r!#Eb$!#=K^<disj_frange!#FTi;!ti$egionsC!#E77not!u|ncell_m!u2n!sw$!#XQ-!#5k-or02I!s@;0!s@85False!y04!s],1!s@9eq!#Hp9!#OW$0I!z_'9micromega:ZM!s1';!#:,$!v%$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!|n=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#4@>!uq$1!vX<8B!uJ&C!y%@CZ!sT$Checker_sound!#5\A1!sxA=!sx0C!y]<4find!y^F8!vHI5!#R9C2!soI!xNF7!#4r76eq_ind!#?6r;gz_str!#>6Z!t&+<DeflSlow6_1p6wf_lb!#8+i>!#WZ'_hullC;!s{Y2DP2Zd4DS6p9ds6p_SIZE!#:hX8DSLayout6p_strm!slZZ!sl&8zsl!t\g=p!#]m&!#KBY!#;6:!wC$!zw7!#8K:!{rE5Psatz06!sOK2!tLN1!#9q?3!sD@1!#39E5!u'K!sOL7!tDF!#3?E5!yWY7BitsLib2BR!yKd!#l'$Fd!sojRZ!#KRr9ds_windo!#g}s7ds_prev!s~w!#gxY!s~Dstrm!w$x_siz!#PVs<ds_hash!t'%!{R`6BR_out!#6pa;dsl_scalars!sqb:dsl_array!#^qf9TreeM!s0$tree_len!toc9dsl_pendA!#Oe_9!s7$!wB]!sm&6mapped!uJb8d!#<h_!tZ&5!#Rs]!tY,p!#4El6ZIface7arr!#dWi!sx/get!#Amdprev!slehead!#B[a;z!}yd!sq'9zsl_input!#GocBlkApi6p8zsl_outA!#<>h6RZmisc!ssi3CST!u_l5rod!$'&e!tg%GDo!#pJ<sub!{wm3arr!#;+r8cs!y\&!#Q%;length!tGs:cs_out_!#@Ru<cs_avai!{3$!xTi<!#a#$_fact!}pc6zp!#>L]!sl'5zp_in!uTi9dsh_flush!svi8!#;v$_i!#Y$5;ZifyClasses;rew_iff!xs$!#W,1Peano2lt!siB5mkrel!#_;;3nat!$'s44Znat5Nat2Z6inj_l!{d=3fs!sC-!#jI$7ListDef3nth!#4Bk3ZRF!tT=snd!$4n@;bv_unsigne!#w;eApip4dp_S!sqi7dp!#IsZ!st65d!{`h!sr+za!#<ycp_zalloc!tcnf!tcb8zp_zfre!#_N_!$>9'9frame_img!#F;_:fields_nth!#L0fl!s1$!#Hefvals!#ug69nth_error!#a@e<ds6!#^t'!svf@!sv/!#_lg!#7d$!#d,$ij!vwY:FillWinMem5!$=SZ!#5y8:zr!#vw'!#BP:8eqb_spec!#8a;7reflect!$=Z=3eqbK!#8C96Forall02I!{oY!#}}$8sidecond!#~mZ!sn+c_deno!{kZ!$#[+3mkE!#9u<app!t/c6NoVa!#QoZ!sm,2F!$&>c3F0'K!x'i5!snY!$JP,4e!#vc$!t^i3!sn`6!|k%01!uLj3!uLj1K!$Z8?5Instr;branch_!sX&!u8i1!#;4_<cell_read_at!#ve78!#ve$_r!#49;9mod_small!#k|E6!$9B^3rdnC!vUc2ed!$_,:?!s<26BvBase=bytes_le_to_Z!u~<7add_0_r!#7=B1!#6M_9scs!#6Nh=!t^%_of_rev!$/#73and!t~[!t7,7pins_okI!{Xi0!#rWD4!y<evv!umc8vb_go!#9Ge8f!soj7rg!so$I!#7%f!#>T`7flat_ok!sk`6sok_ok!~,K>Riscv!sE+8store!tR\!vu,>symex_!su'I!#U}8e!#U;Ee!#VIA7!#W4%!sMB9and_morph!#7y8!#Wv$fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#XtDapp!v@>9is_nonneg!#7$;>pow_po!sND:pow!sJ'!td59SatDivModCZ_mod!sP&!s{C6to_na!#7<c8!}Z&!~Kd;!zT&ou!$5;t7dfCx2np!#At_9sym!$q1%1!#4@`sentry00K!slg!tZa!uK-!#5w`3run!xqd!uH$!t]%!$u3=N00!#`H@5bv_eq!#8>`regs!#8>d_reg!#;Mdchang!#{sZ!sn-sr_pi!$#/Z!uJ&5sr_id!v5ainv!vyc4s_pc!sh`9mem!#Eo^!v-+_log!#JDU7CatExec6wbytes!#IZRZ_to_le_!sc$!$O49x!$URfw_4p;DI_!$[c]!sx2x_1p=DI_s!$[[^!#e#5HREGS_via!|7c:!$[5$_sub!#P1E7".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

(* ===== the model of the string states (       's D6U/Defl6x_2 text, image-free) ===== *)

(** what each flush of the header states needs *)
Definition HI (X : deflate_state) : Prop :=
  0 <= ds_bi_valid X < 8 /\ 0 <= ds_bi_buf X < 2 ^ 16 /\ ds_pending_out X = 0
  /\ 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 /\ 0 <= cs_total_out (ds_strm X) < 2 ^ 64.

Lemma tfb_id : forall X, 0 <= ds_bi_valid X < 8 -> tr_flush_bits X = X.
Proof.
  intros X H. unfold tr_flush_bits, bi_flush.
  rewrite (proj2 (Z.eqb_neq (ds_bi_valid X) 16) ltac:(lia)), (proj2 (Z.leb_gt 8 (ds_bi_valid X)) ltac:(lia)).
  reflexivity.
Qed.

Lemma HI_put_byte : forall X c, HI X -> HI (put_byte X c).
Proof.
  intros X c (B1 & B2 & Po & Av & Tt). unfold HI.
  rewrite DeflateSetters.bi_valid_put_byte, DeflateSetters.bi_buf_put_byte, DeflateSetters.pending_out_put_byte,
          DeflateSetters.strm_put_byte. repeat split; lia.
Qed.

Lemma HI_adler : forall X v, HI X -> HI (set_strm X (cset_adler (ds_strm X) v)).
Proof.
  intros X v (B1 & B2 & Po & Av & Tt). unfold HI.
  rewrite DeflateSetters.bi_valid_set_strm, DeflateSetters.bi_buf_set_strm, DeflateSetters.pending_out_set_strm,
          DeflateSetters.strm_set_strm. revert Av Tt. destruct (ds_strm X). cbn. intros. repeat split; lia.
Qed.

Lemma HI_status : forall X v, HI X -> HI (set_status X v).
Proof. intros X v H. destruct X. exact H. Qed.

Lemma HI_gzindex : forall X v, HI X -> HI (set_gzindex X v).
Proof. intros X v H. destruct X. exact H. Qed.

Lemma HI_flush : forall X, HI X -> 0 <= ds_pending X < 2 ^ 31 -> ds_pending (flush_pending X) = 0 -> HI (flush_pending X).
Proof.
  intros X HX Hp. pose proof HX as (B1 & B2 & Po & Av & Tt).
  unfold flush_pending. rewrite (tfb_id X B1). cbv zeta. rewrite wrap32_mod, (Z.mod_small (ds_pending X)) by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)) as [L|L];
    (match goal with |- context [if ?a =? 0 then _ else _] => destruct (Z.eqb_spec a 0) as [Z0|Z0] end;
     [intros _; exact HX|]);
    dsred;
    (match goal with |- context [if ?a =? 0 then _ else _] => destruct (Z.eqb_spec a 0) as [P0|P0] end;
     intros H0; [| dsred in H0; lia]);
    unfold HI; dsred; cbn [cs_avail_out cs_total_out cset_avail_out cset_total_out];
    rewrite ?DeflateSetters.cs_avail_out_cs_emit, ?DeflateSetters.cs_total_out_cs_emit; repeat split;
    rewrite ?wrap64_mod; try lia;
    apply Z.mod_pos_bound; lia.
Qed.

Lemma fp_counts : forall X, HI X -> 0 <= ds_pending X < 2 ^ 31 ->
  0 <= ds_pending (flush_pending X) <= ds_pending X /\ cs_adler (ds_strm (flush_pending X)) = cs_adler (ds_strm X).
Proof.
  intros X HX Hp. pose proof HX as (B1 & B2 & Po & Av & Tt).
  unfold flush_pending. rewrite (tfb_id X B1). cbv zeta. rewrite wrap32_mod, (Z.mod_small (ds_pending X)) by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)) as [L|L];
    (match goal with |- context [if ?a =? 0 then _ else _] => destruct (Z.eqb_spec a 0) as [Z0|Z0] end;
     [split; [lia | reflexivity]|]);
    dsred;
    (match goal with |- context [if ?a =? 0 then _ else _] => destruct (Z.eqb_spec a 0) as [P0|P0] end);
    dsred; cbn [cs_adler cset_avail_out cset_total_out]; rewrite ?DeflateSetters.cs_adler_cs_emit; split; lia.
Qed.

Lemma fp_keeps : forall X, HI X ->
  ds_pending_buf_size (flush_pending X) = ds_pending_buf_size X /\ ds_pending_buf (flush_pending X) = ds_pending_buf X
  /\ ds_gzhead (flush_pending X) = ds_gzhead X /\ ds_gzindex (flush_pending X) = ds_gzindex X.
Proof.
  intros X (B1 & _). unfold flush_pending. rewrite (tfb_id X B1). cbv zeta.
  repeat (match goal with |- context [if ?a then _ else _] => destruct a end); dsred; repeat split; reflexivity.
Qed.

Fixpoint str_loopm (fuel : nat) (gzh : gz_header) (str : list Z) (s : deflate_state) (beg : Z)
  : (deflate_state * Z) + deflate_state :=
  match fuel with
  | O => inl (s, beg)
  | Datatypes.S f =>
      let '(s1, beg1, stop) :=
        if ds_pending s =? ds_pending_buf_size s then
          let x := flush_pending (hcrc_update gzh s beg) in
          if negb (ds_pending x =? 0) then (x, beg, true) else (x, 0, false)
        else (s, beg, false) in
      if stop then inr s1
      else
        let val := buf_get str (ds_gzindex s1) in
        let s2 := put_byte (set_gzindex s1 (ds_gzindex s1 + 1)) val in
        if val =? 0 then inl (s2, beg1) else str_loopm f gzh str s2 beg1
  end.

Lemma str_loopm_eq : forall n gzh str s beg,
  str_loop n gzh str s beg
  = match str_loopm n gzh str s beg with inl p => inl p | inr x => inr (set_last_flush x (-1)) end.
Proof.
  induction n as [|n IH]; intros gzh str s beg; [reflexivity|].
  cbn [str_loop str_loopm].
  destruct (ds_pending s =? ds_pending_buf_size s);
    [destruct (negb (ds_pending (flush_pending (hcrc_update gzh s beg)) =? 0)) |];
    cbv beta iota zeta; try reflexivity;
    match goal with |- context [if (buf_get ?a ?b =? 0) then _ else _] => destruct (buf_get a b =? 0) end;
    [reflexivity | apply IH | reflexivity | apply IH].
Qed.

Definition gzx_name (h : gz_header) (X : deflate_state) : deflate_state * bool :=
  match gzh_name h with
  | None => (set_status X COMMENT_STATE, false)
  | Some l =>
      match str_loopm (Datatypes.S (length l)) h l X (ds_pending X) with
      | inl (s1, beg1) => (set_status (set_gzindex (hcrc_update h s1 beg1) 0) COMMENT_STATE, false)
      | inr x => (x, true)
      end
  end.

Lemma gzx_name_eq : forall h X, ds_status X = NAME_STATE ->
  deflate_name_state h X = let '(st, b) := gzx_name h X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Proof.
  intros h X Hs. unfold deflate_name_state, gzx_name. rewrite Hs, Z.eqb_refl. cbv [negb].
  destruct (gzh_name h) as [l|]; [|reflexivity]. cbn [gz_str]. rewrite str_loopm_eq.
  destruct (str_loopm _ h l X (ds_pending X)) as [[s1 beg1]|x]; reflexivity.
Qed.

Lemma adler_crc_pending : forall X beg,
  cs_adler (ds_strm (crc_pending X beg))
  = crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) beg (ds_pending X - beg)).
Proof. intros X beg. unfold crc_pending. dsred. destruct (ds_strm X). reflexivity. Qed.

(** the NUL bounds the string loop's index *)
Lemma nul_len_zero : forall l, buf_get l (Z.of_nat (Defl6x_1p.nul_len l)) = 0.
Proof.
  induction l as [|b l IH]; [reflexivity|]. cbn [Defl6x_1p.nul_len]. destruct (Z.eqb_spec b 0) as [->|Nb]; [reflexivity|].
  unfold buf_get in *. rewrite Nat2Z.id in *. cbn [nth]. exact IH.
Qed.

Lemma buf_nz_lt : forall l i, 0 <= i <= Z.of_nat (Defl6x_1p.nul_len l) -> buf_get l i <> 0 -> i < Z.of_nat (Defl6x_1p.nul_len l).
Proof.
  intros l i Hi Hn. destruct (Z.eq_dec i (Z.of_nat (Defl6x_1p.nul_len l))) as [->|Ne]; [|lia].
  exfalso. apply Hn. apply nul_len_zero.
Qed.

Lemma nul_len_le : forall l, (Defl6x_1p.nul_len l <= length l)%nat.
Proof. induction l as [|b l IH]; [reflexivity|]. cbn [Defl6x_1p.nul_len length]. destruct (b =? 0); lia. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 64).
Hypothesis HF : DFH ROM mem S p zp ds flush ra sp.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6p DEFL_FR6p := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6_1p.HREGS S p flush sp).

Let HL : ZRH6p DEFL_K6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Hypothesis MEMCPY : memcpy_run6p.
Hypothesis TFBITS : tr_flush_bits_run6p.

(* ===== the walk kit (Defl6x_1p's) ===== *)

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6_1p.HREGS_via S p flush sp _ _ _ HRG Hfr); reflexivity.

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
            | symex_read_auto
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia] ].

Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6p_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped, DEFL_K6p in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dp_S _ _ _ HP) as PS; pose proof (dp_strm _ _ _ HP) as Pstrm; pose proof (dp_in _ _ _ HP) as Pin;
  pose proof (dp_za _ _ _ HP) as Pza; pose proof (dp_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof (frame_img _ _ _ _ _ _ _ _ _ HF) as FRI.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DEFL_K6p in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P20 := fresh "P20" in
  pose proof HRG as (P8 & P2 & P9 & P20).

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

Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Local Ltac zs_cell Zs lem C := pose proof (lem DPImg.psegs _ _ _ _ _ Zs) as C.
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.
Local Ltac frx Hfr := rewrite (Hfr _ ltac:(eapply reg_in_sub; [| eassumption]; reflexivity)).

(* the stops of the NAME runs: the loop's joins, the returns from its calls, COMMENT's body, the early return and the
   callees *)
Definition dfCx2np : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrP.f_deflate + 0x97c)); (addr! (AddrP.f_deflate + 0x990)); (addr! (AddrP.f_deflate + 0x9c0));
       (addr! (AddrP.f_deflate + 0x9f0)); (addr! (AddrP.f_deflate + 0x9fc)); (addr! (AddrP.f_deflate + 0xa08));
       (addr! (AddrP.f_deflate + 0xa30)); (addr! (AddrP.f_deflate + 0xa94)); (addr! (AddrP.f_deflate + 0xabc));
       (addr! (AddrP.f_deflate + 0xad4)); (addr! (AddrP.f_deflate + 0xd98));
       AddrP.f_crc32; AddrP.f_crc32_z; AddrP.f__tr_flush_bits; AddrP.f_memcpy; AddrP.f_flush_pending] [].

Local Ltac runn pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dfCx2np fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Abbreviation DI_put_byte := (Defl6w_4p.DI_put_byte ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_status := (Defl6_1p.DI_st_status ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_adler := (Defl6_1p.DI_st_adler ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_gzindex := (Defl6x_1p.DI_st_gzindex ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_scratch6p := (Defl6x_1p.DI_scratch6p ROM mem S p zp ds flush ra sp HF).
Local Abbreviation gzx_cell_m := (Defl6x_1p.gzx_cell_m ROM mem S p zp ds sp).
Local Abbreviation gzx_apart := (Defl6x_1p.gzx_apart S p zp ds sp).
Local Abbreviation gzx_regions := (Defl6x_1p.gzx_regions S p zp ds sp).
Local Abbreviation gzx_apart3 := (Defl6x_1p.gzx_apart3 S p zp ds sp).
Local Abbreviation gzx_cell_ap := (Defl6x_1p.gzx_cell_ap S p zp ds sp).
Local Abbreviation gzx_apart_hull := (Defl6x_1p.gzx_apart_hull ROM mem S p zp ds flush ra sp HF).
Local Ltac rcin := cbn; repeat (first [left; reflexivity | right]).

(** the registers NAME_STATE's P run may change: crc32's / memcpy's / _tr_flush_bits' clobbers, ra, and the inlined
    flush_pending's s2 (state), s3 (length, zero-extended), s5 (length) *)
Definition NM_CLOB : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 21; 28; 29; 30; 31]%bv.

Local Ltac gx2sc :=
  first [ reflexivity | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm; lia
        | rewrite ?Z.shiftr_div_pow2 by lia; rewrite Defl6x_1p.land255_mod; reflexivity
        | match goal with |- ?g => fail 100 "SIDE" g end ].
Local Ltac gx2scd := first [ reflexivity | lia | dsred; lia | dsred; reflexivity | gx2sc ].

(* ===== the string loop's invariant (       's SI) ===== *)

Definition SI (Y : deflate_state) (beg : Z) : Prop :=
  HI Y /\ 0 <= beg <= ds_pending Y /\ ds_pending Y <= PBL /\ ds_pending_buf_size Y = PBL
  /\ 0 <= cs_adler (ds_strm Y) < 2 ^ 64
  /\ (forall i, 0 <= i < ds_pending Y -> 0 <= arr_get (ds_pending_buf Y) i < 256)
  /\ arr_len (ds_pending_buf Y) = PBL.

Lemma SI_copy : forall Y beg g v, SI Y beg -> ds_pending Y < PBL -> SI (put_byte (set_gzindex Y g) v) beg.
Proof using .
  intros Y beg g v (HY & Hb & Hp & Hpbs & Had & Hby & Hlen) Hlt.
  assert (E1 : ds_pending (set_gzindex Y g) = ds_pending Y) by (dsred; reflexivity).
  assert (E2 : ds_pending_buf (set_gzindex Y g) = ds_pending_buf Y) by (dsred; reflexivity).
  unfold SI. split; [apply HI_put_byte, HI_gzindex; exact HY|].
  rewrite DeflateSetters.pending_put_byte, E1. split; [lia|]. split; [lia|].
  split; [unfold put_byte; dsred; exact Hpbs|].
  split; [rewrite DeflateSetters.strm_put_byte; dsred; exact Had|].
  split; [| rewrite Defl6x_1p.pblen_put, E2; exact Hlen].
  intros i Hi. apply Defl6x_1p.pb_put; [rewrite E1, E2; exact Hby | rewrite E1, E2; lia |].
  rewrite DeflateSetters.pending_put_byte, E1. lia.
Qed.

Lemma SI_adler : forall Y beg v, SI Y beg -> 0 <= v < 2 ^ 64 -> SI (set_strm Y (cset_adler (ds_strm Y) v)) beg.
Proof using .
  intros Y beg v (HY & Hb & Hp & Hpbs & Had & Hby & Hlen) Hv. unfold SI.
  assert (Ea : cs_adler (cset_adler (ds_strm Y) v) = v) by (destruct (ds_strm Y); reflexivity).
  split; [apply HI_adler; exact HY|]. dsred. try rewrite Ea.
  repeat match goal with |- _ /\ _ => split end; try lia; try assumption; intros i Hi; apply Hby; lia.
Qed.

Lemma SI_flush0 : forall Y beg, SI Y beg -> PBL < 2 ^ 31 -> ds_pending (flush_pending Y) = 0 -> SI (flush_pending Y) 0.
Proof using .
  intros Y beg (HY & Hb & Hp & Hpbs & Had & Hby & Hlen) HPL H0.
  pose proof (fp_keeps Y HY) as (K1 & K2 & _ & _). pose proof (fp_counts Y HY ltac:(lia)) as (_ & Ka).
  unfold SI. split; [apply HI_flush; [exact HY | lia | exact H0]|].
  rewrite H0, K1, K2, Ka. repeat match goal with |- _ /\ _ => split end; try lia; try assumption. all: intros i Hi; lia.
Qed.

Lemma SI_s : forall Y beg v, SI Y beg -> SI (set_status Y v) (ds_pending (set_status Y v)).
Proof using .
  intros Y beg v (HY & Hb & Hp & Hpbs & Had & Hby & Hlen). unfold SI.
  split; [apply HI_status; exact HY|]. dsred.
  repeat match goal with |- _ /\ _ => split end; try lia; try assumption.
Qed.

Lemma SI_sg : forall Y beg v w, SI Y beg -> SI (set_status (set_gzindex Y w) v) (ds_pending (set_status (set_gzindex Y w) v)).
Proof using .
  intros Y beg v w (HY & Hb & Hp & Hpbs & Had & Hby & Hlen). unfold SI.
  split; [apply HI_status, HI_gzindex; exact HY|]. dsred.
  repeat match goal with |- _ /\ _ => split end; try lia; try assumption.
Qed.

(* ===== the inlined flush_pending (+0xa4c .. +0xad4) ===== *)

(** flush_pending's precondition on P (FlushPend6u.fp_pre's text: avail_out below 2^32) *)
Definition fp_pre6 (X : deflate_state) : Prop :=
  let X1 := tr_flush_bits X in
  BINV PBL X /\ 0 <= ds_pending X1 <= PBL /\ ds_pending X1 < 2 ^ 31 /\ 0 <= ds_pending_out X1 /\ ds_pending_out X1 + fp_len X1 <= PBL
  /\ 0 <= cs_avail_out (ds_strm X1) < 2 ^ 32 /\ 0 <= cs_total_out (ds_strm X1) < 2 ^ 64.

Lemma fp_pre_HI : forall X, HI X -> 0 <= ds_pending X <= PBL -> PBL < 2 ^ 31 -> fp_pre6 X.
Proof using .
  intros X (B1 & B2 & Po & Av & Tt) Hp HPb. unfold fp_pre6. cbv zeta. rewrite (tfb_id X B1).
  destruct (fp_len_eq X ltac:(lia) ltac:(lia)) as (_ & F1 & _).
  unfold BINV. repeat split; lia.
Qed.

(** +0xa4c: s2 := strm->state, _tr_flush_bits(s2) (ra := +0xa58) *)
Lemma nfa_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 10 = zw strm ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x9fc)) : word) m s6p_rom)
                       (mkst R ((waddr! AddrP.f__tr_flush_bits) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS R /\ getr R 10 = zw S /\ getr R 18 = zw S /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xa08)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 18]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG P10. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_state) Z56.
  runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat)] 20%nat
    (@nil bool) [RVal (EVar 32)] NoBounds (@nil Z).
  all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
  split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|].
  (fr_weak Hfr).
Qed.

(** +0xa08 (back from _tr_flush_bits; s2 = state): a0 := strm, len := MIN(pending, avail_out) in s3; len = 0 -> +0x97c;
    else memcpy(next_out, pending_out, len) (ra := +0xa30).
                      , zlib 1.4 (plain listing                     , deflate+0x410 ..): `ld s3,40(s2)` (pending), `lwu
    a1,32(s1)` (avail_out, zero-extended), `bltu s3,a1` (pending < avail_out keeps s3), else s3 := avail_out; the
    length lives in s3 and a2 only (1.3.1 also kept it in s5), so the s5 conjunct goes. *)
Lemma nfc_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 18 = zw S ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= ds_pending_out X <= PBL ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xa08)) : word) m s6p_rom)
                       (mkst R (fpa_pc X ((waddr! (AddrP.f_deflate + 0x97c)) : word) ((waddr! AddrP.f_memcpy) : word)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS R /\ getr R 18 = zw S
    /\ (fp_len X = 0 -> getr R 10 = zw strm)
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 19 = zw (fp_len X)
        /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xa30)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 19; 21]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m X HDI HRG P18 Hpd Hav Hpo. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_out C32.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24.
  destruct (fp_len_eq X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  unfold fpa_pc.
  Local Ltac nfc_fin R Hms HRG HR Hfr :=
    exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|];
    split; [reg1 HR Hfr|];
    split; [first [intros Hc; exfalso; lia | intros _; reg1 HR Hfr]|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hlt|Hge].
  - assert (EM : fp_len X = ds_pending X) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat)] 30%nat
        [true; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      nfc_fin R Hms HRG HR Hfr.
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat)] 30%nat
        [true; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      nfc_fin R Hms HRG HR Hfr.
  - assert (EM : fp_len X = cs_avail_out (ds_strm X)) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat)] 30%nat
        [false; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      nfc_fin R Hms HRG HR Hfr.
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat)] 30%nat
        [false; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      nfc_fin R Hms HRG HR Hfr.
Qed.

(** +0xa30 (back from memcpy; s2 = state, s3 = len): next_out / avail_out / total_out / pending_out / pending,
    pending_out := pending_buf when pending is left 0, a0 := strm, +0x97c (1.4: the reads are pending_out, next_out,
    avail_out, total_out, pending, and pending_buf last) *)
Lemma nfd_blk : forall regs m1 M0 X len,
  DI m1 M0 X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 18 = zw S -> getr regs 19 = zw len ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xa30)) : word) M0 s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0x97c)) : word) (fp_tower S p zp M0 X len) s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 M0 X len HDI HRG Q18 Q19 Hlen Hpd Hav Hpo0 Hpo1 Htot. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_out C32. sc_cell Hsc ds6p_pending_buf C16.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24. zs_cell Zs (@zsl_total_out) Z40.
  apartF 1%nat 6%nat A16.
  unfold fp_tower.
  Local Ltac nfd_fin R Hms HRG HR Hfr :=
    rewrite ?le_bytes_sx32 in Hms;
    exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat); (19, EVar 36%nat)] 30%nat [false]
      [RVal (EVar 38); RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. nfd_fin R Hms HRG HR Hfr.
  - runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat); (19, EVar 36%nat)] 30%nat [true]
      [RVal (EVar 38); RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. nfd_fin R Hms HRG HR Hfr.
Qed.

(** the inlined flush_pending from +0xa4c to +0x9cc, against the model's flush_pending (Defl6_4p.call_fpn's proof) *)
Lemma nm_flushp : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> fp_pre6 X ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x9fc)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0x97c)) : word) M s6p_rom)
    /\ DI m1 M (flush_pending X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r NM_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m X HDI HRG P10 (HBI & Hp1 & Hp31 & Hpo0 & Hpo1 & Hav & Htot).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). unfold DEFL_K6p in Hsp.
  pose proof (wf_lbs _ HWF) as Wlbs.
  destruct (nfa_blk regs m1 m X HDI HRG P10) as (R1 & Hms1 & HRG1 & A10 & A18 & A1 & Hfr1).
  destruct (call_bits _ _ _ _ _ _ _ _ _ _ _ TFBITS HH R1 m1 m X ((waddr! (AddrP.f_deflate + 0xa08)) : word) HDI
              ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) A10 A1) as (R2 & M2 & Hms2 & HDI2 & Hfr2 & Hag2).
  set (X1 := tr_flush_bits X) in *.
  assert (HRG2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS R2) by (hregs_via HRG1 Hfr2).
  assert (B18 : getr R2 18 = zw S) by (rewrite (Hfr2 18%bv eq_refl); exact A18).
  pose proof (fp_len_eq X1 ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
  destruct (nfc_blk R2 m1 M2 X1 HDI2 HRG2 B18 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R3 & Hms3 & HRG3 & C18 & Hz3 & Hnz3 & Hfr3).
  rewrite DeflM.flush_pending_eq. cbv zeta. fold X1. unfold fpa_pc in Hms3.
  destruct (fp_len X1 =? 0) eqn:Efl.
  - apply Z.eqb_eq in Efl.
    exists R3, M2. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI2|]. split; [exact HRG3|]. split; [exact (Hz3 Efl)|].
    intros r Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - apply Z.eqb_neq in Efl. destruct (Hnz3 Efl) as (B10 & B11 & B12 & B19 & B1).
    remember (Z.to_nat (fp_len X1)) as n eqn:En. assert (EL : fp_len X1 = Z.of_nat n) by lia. rewrite EL in *.
    destruct (call_mc _ _ _ _ _ _ _ _ _ _ _ MEMCPY HH R3 m1 M2 X1 n ((waddr! (AddrP.f_deflate + 0xa30)) : word) HDI2
                ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) B1 B10 B11 B12) as (R4 & Hms4 & D10 & Hfr4).
    set (M3 := wbytes M2 _ _) in Hms4.
    assert (HDI3 : DI M3 M3 X1).
    { subst M3. apply (DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 _ HDI2). rewrite fbytes_length. lia. }
    assert (HRG4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS R4) by (hregs_via HRG3 Hfr4).
    destruct (nfd_blk R4 M3 M3 X1 (Z.of_nat n) HDI3 HRG4 ltac:(rewrite (Hfr4 18%bv eq_refl); exact C18)
                ltac:(rewrite (Hfr4 19%bv eq_refl); exact B19)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R5 & Hms5 & HRG5 & E10 & Hfr5).
    assert (HDI5 : DI m1 (fp_tower S p zp M3 X1 (Z.of_nat n)) (fp_tail X1 (Z.of_nat n))).
    { pose proof (fp_finish _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 n (cs_total_out (ds_strm X1) + Z.of_nat n) HDI2
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(reflexivity)) as HD6.
      cbv zeta in HD6. subst M3. unfold fp_tower. cbv zeta. exact HD6. }
    exists R5, (fp_tower S p zp M3 X1 (Z.of_nat n)).
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
            eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|]. split; [exact E10|].
    intros r Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

(* ===== NAME_STATE's blocks ===== *)

Definition ret_pc (b : bool) (pc0 : word) : word := if b then ((waddr! (AddrP.f_deflate + 0xd98)) : word) else pc0.

Definition pend_pc (X : deflate_state) (pc0 : word) : word :=
  if ds_pending X =? 0 then pc0 else ((waddr! (AddrP.f_deflate + 0xd98)) : word).

(** the record's string pointer cell (name at 40, comment at 56) in DI's current memory *)
Local Ltac gz_ptr_cell GC GA HDI m1 m X CP which :=
  let G0 := fresh "G0" in let G1 := fresh "G1" in let G8 := fresh "G8" in let AG := fresh "AG" in
  pose proof GC as (G0 & G1 & G8 & _);
  pose proof GA as (AG & _);
  lazymatch which with
  | 40 => pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CP & _)
  | 56 => pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CP & _)
  end;
  apply (gzx_cell_m m1 m X) in CP; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ which 8); [exact GA | rcin | lia] | lia | cbn; lia].

(** the record's hcrc cell in DI's current memory, with its unsigned value named *)
Local Ltac hcrc_cell GC GA HDI m1 m X h Chc hc32 Ehc32 Rhc32 :=
  let G0 := fresh "G0" in let G1 := fresh "G1" in let G8 := fresh "G8" in let Rhc := fresh "Rhc" in
  let AG := fresh "AG" in
  pose proof GC as (G0 & G1 & G8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Chc & Rhc & _);
  pose proof GA as (AG & _);
  apply (gzx_cell_m m1 m X) in Chc; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 68 4); [exact GA | rcin | lia] | lia | cbn; lia];
  pose proof (Z.mod_pos_bound (gzh_hcrc h) (2 ^ 32) ltac:(lia)) as Rhc32;
  remember (gzh_hcrc h mod 2 ^ 32) as hc32 eqn:Ehc32.

(** +0x9b8: no name -> status := COMMENT_STATE, +0xb2c; else a2 := pending (beg), the loop head +0xa10 *)
Definition nm_entry_pc (h : gz_header) : word :=
  match gzh_name h with None => ((waddr! (AddrP.f_deflate + 0xad4)) : word) | Some _ => ((waddr! (AddrP.f_deflate + 0x9c0)) : word) end.

Lemma nm_entryp : forall regs m1 m X G E N C h,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> ds_gzhead X = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= ds_pending X < 2 ^ 62 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x968)) : word) m s6p_rom) (mkst R (nm_entry_pc h) M s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS R
    /\ (gzh_name h = None -> DI m1 M (set_status X COMMENT_STATE))
    /\ (gzh_name h <> None -> M = m /\ getr R 12 = zw (ds_pending X))
    /\ (forall r : reg, reg_in r [11; 12]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m X G E N C h HDI HRG EG GC GA Hp.
  gz_ptr_cell GC GA HDI m1 m X CN 40.
  pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RN & _ & _ & _ & _ & _ & SN & _).
  pose proof (Defl6x_1p.gzx_str_nz _ _ _ SN ltac:(lia)) as NZN.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPImg.psegs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6p_pending C40.
  unfold nm_entry_pc. destruct (gzh_name h) as [l|] eqn:EN.
  - apply Z.ltb_lt in NZN.
    runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 100%nat
      [false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 64); (38%nat, 2 ^ 62)] [G; N; ds_pending X].
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; discriminate Hc|]. split; [intros _; split; [reflexivity | (reg1 HR Hfr)]|].
    (fr_weak Hfr).
  - apply Z.ltb_ge in NZN. replace N with 0 in * by lia.
    runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 100%nat
      [true] [RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79)] [G].
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; eapply DI_st_status; [exact HDI | reflexivity]|].
    split; [intros Hc; exfalso; exact (Hc eq_refl)|]. (fr_weak Hfr).
Qed.

(** +0xa10, the loop head (a2 = beg, a0 = strm): pending <> pending_buf_size -> the byte copy at +0x9e0 (a1 = gzhead,
    a3 = pending); else HCRC_UPDATE(beg)'s crc32 call (ra := +0xa40) or straight to the inlined flush at +0xa4c *)
Definition nm_head_pc (h : gz_header) (Y : deflate_state) (beg : Z) : word :=
  if ds_pending Y =? ds_pending_buf_size Y then
    (if negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) then ((waddr! AddrP.f_crc32_z) : word)
     else ((waddr! (AddrP.f_deflate + 0x9fc)) : word))
  else ((waddr! (AddrP.f_deflate + 0x990)) : word).

Lemma nm_headp : forall regs m1 m Y beg G E N C h,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 12 = zw beg -> getr regs 10 = zw strm ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= beg <= ds_pending Y -> ds_pending Y < 2 ^ 31 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 ->
  0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x9c0)) : word) m s6p_rom) (mkst R (nm_head_pc h Y beg) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS R
    /\ (ds_pending Y <> ds_pending_buf_size Y ->
        getr R 11 = zw G /\ getr R 12 = zw beg /\ getr R 13 = zw (ds_pending Y) /\ getr R 10 = zw strm)
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = true ->
        getr R 1 = ((waddr! (AddrP.f_deflate + 0x9f0)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending Y - beg))
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = false ->
        getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y beg G E N C h HDI HRG P12 P10 EG GC GA Hb Hp Hpb Had.
  hcrc_cell GC GA HDI m1 m Y h Chc hc32 Ehc32 Rhc32.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPImg.psegs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6p_pending C40. pose proof (fields_nth DPImg.psegs m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  sc_cell Hsc ds6p_pending_buf C16. zs_cell Zs (@zsl_adler) Z96.
  unfold nm_head_pc. destruct (Z.eqb_spec (ds_pending Y) (ds_pending_buf_size Y)) as [Eq|Ne].
  2: { runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 39%nat); (10, EVar 35%nat)] 100%nat
         [true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)]
         [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31)]
         [ds_pending_buf_size Y; ds_pending Y; G; beg].
       all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
       clear_aparts.
       eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
       split; [intros _; repeat split; (reg1 HR Hfr)|].
       split; [intros Hc; lia|]. split; [intros Hc; lia|]. (fr_weak Hfr). }
  destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb andb].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 39%nat); (10, EVar 35%nat)] 100%nat
      [false; true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (ELit 0)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31)]
      [ds_pending_buf_size Y; ds_pending Y; G; beg].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; lia|]. split; [intros _ Hc; discriminate Hc|].
    split; [intros _ _; (reg1 HR Hfr)|]. (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec beg (ds_pending Y)) as [Lb|Lb].
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 39%nat); (10, EVar 35%nat)] 100%nat
        [false; false; false]
        [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32); (41%nat, 2 ^ 63);
         (42%nat, 2 ^ 64)]
        [ds_pending_buf_size Y; ds_pending Y; G; beg; hc32; PB; cs_adler (ds_strm Y)].
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc; lia|]. split; [intros _ _; repeat split; (reg1 HR Hfr)|].
      split; [intros _ Hc; discriminate Hc|]. (fr_weak Hfr).
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 39%nat); (10, EVar 35%nat)] 100%nat
        [false; false; true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 40)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32)]
        [ds_pending_buf_size Y; ds_pending Y; G; beg; hc32].
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc; lia|]. split; [intros _ Hc; discriminate Hc|].
      split; [intros _ _; (reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

(* ===== HCRC_UPDATE(beg): crc32(strm->adler, pending_buf + beg, pending - beg) (P's ZRH6p has no pending_buf > 0 field:
   [0 < PB] is a premise, as in Defl6x_1p.call_crc_pbp) ===== *)

Lemma call_crc_pbop : forall regs m1 m X beg (ra' : word),
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 1 = ra' -> ret_ok ra' -> 0 < PB ->
  getr regs 10 = zw (cs_adler (ds_strm X)) -> getr regs 11 = zw (PB + beg) -> getr regs 12 = zw (ds_pending X - beg) ->
  0 <= beg < ds_pending X -> ds_pending X <= PBL -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  (forall i, 0 <= i < ds_pending X -> 0 <= arr_get (ds_pending_buf X) i < 256) ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_crc32_z) : word) m s6p_rom) (mkst R ra' M s6p_rom)
    /\ DI m1 M X /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS R
    /\ getr R 10 = zw (cs_adler (ds_strm (crc_pending X beg)))
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r)
    /\ 0 <= cs_adler (ds_strm (crc_pending X beg)) < 2 ^ 32.
Proof using HWF.
  intros regs m1 m X beg ra' HDI HRG P1 Hret UPB1 P10 P11 P12 Hb Hp Had Hby. pose proof HRG as (P8 & P2 & P9 & P20).
  rewrite adler_crc_pending.
  set (k := Z.to_nat (ds_pending X - beg)).
  assert (Esl : arr_slice (ds_pending_buf X) beg (ds_pending X - beg)
                = map (fun b : byte => bv_unsigned b) (fbytes (arr_get (ds_pending_buf X)) beg k)).
  { unfold arr_slice. symmetry. subst k. apply bZ_fbytes_slice. intros i Hi. apply Hby. lia. }
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HB as (_ & _ & _ & Hpb & Epbl & _).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold DEFL_K6p, DEFL_FR6p in Hsp, MF.
  apartF 0%nat 5%nat A05.
  pose proof (wf_lbs _ HWF) as Wlbs.
  assert (Hrd : rdn DPImg.psegs m (zw (PB + beg)) (length (fbytes (arr_get (ds_pending_buf X)) beg k))
                = Some (fbytes (arr_get (ds_pending_buf X)) beg k)).
  { rewrite fbytes_length. apply (cells_rdn DPImg.psegs m PB PBL); [exact Hpb | lia | subst k; rewrite Z2Nat.id by lia; lia | lia | lia]. }
  destruct (Defl6x_1p.Crc6pZ.crc32z_run6p_rl ROM (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m regs (cs_adler (ds_strm X)) (PB + beg)
              (fbytes (arr_get (ds_pending_buf X)) beg k) SP ra'
              Hrd Had ltac:(lia) ltac:(rewrite fbytes_length; subst k; rewrite Z2Nat.id by lia; lia)
              ltac:(rewrite fbytes_length; subst k; rewrite Z2Nat.id by lia; lia) ltac:(unfold Crc6p.CRC_FR6P; lia) ltac:(lia)
              ltac:(unfold Crc6p.CRC_FR6P; intros x Hx; apply MF; lia)
              ltac:(rewrite fbytes_length; subst k; rewrite Z2Nat.id by lia; unfold Crc6p.CRC_FR6P; intros _; lia)
              HRD Hret P1 P2 P10 P11 ltac:(rewrite fbytes_length; subst k; rewrite Z2Nat.id by lia; exact P12))
    as (R & M & Hms & A10 & A2 & Hfr & Hag & HGR').
  exists R, M. symex_pc_lit_in Hms. split; [exact Hms|].
  split; [eapply (DI_scratch6p m1 m M X _ HDI Hag); [| exact HGR']; unfold Crc6p.CRC_FR6P, DEFL_K6p; intros x Hx; cbn in Hx; lia|].
  split.
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6_1p.HREGS. rewrite (Hfr 8%bv eq_refl), (Hfr 9%bv eq_refl), (Hfr 22%bv eq_refl). repeat split; assumption. }
  split; [change (reg_get R 10 = zw (crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) beg (ds_pending X - beg))));
          rewrite A10, Esl; reflexivity|].
  split; [exact Hfr|].
  rewrite Esl. apply crc32_upd_range. intros b Hb'. apply in_map_iff in Hb' as (x & <- & _).
  pose proof (bv_unsigned_in_range _ x) as Rx. unfold bv_modulus in Rx. cbn in Rx. lia.
Qed.

(** +0xa40 (back from the crc32 call with a0 = the crc): adler := a0, a0 := strm, the inlined flush at +0xa4c *)
Lemma nm_crcretp : forall regs m1 m Y v,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 10 = zw v -> 0 <= v < 2 ^ 64 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x9f0)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0x9fc)) : word) M s6p_rom)
    /\ DI m1 M (set_strm Y (cset_adler (ds_strm Y) v)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y v HDI HRG P10 Hv.
  open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) Z96. apartF 1%nat 6%nat A16.
  runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 36%nat)] 100%nat
    (@nil bool) NoReads [(36%nat, 2 ^ 64)] [v].
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv]|].
  split; [(hregs_via HRG Hfr)|].
  split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

(** +0x9cc (after the flush): pending output left -> +0xdf8; else the byte copy at +0x9e0 with a1 := gzhead,
    a2 := 0 (beg), a3 := 0 *)
Lemma nm_fretp : forall regs m1 m Y G,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> ds_gzhead Y = G -> 0 < G < 2 ^ 64 - 79 -> 0 <= ds_pending Y < 2 ^ 62 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x97c)) : word) m s6p_rom)
                       (mkst R (pend_pc Y ((waddr! (AddrP.f_deflate + 0x990)) : word)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS R /\ (ds_pending Y = 0 -> getr R 11 = zw G /\ getr R 12 = zw 0 /\ getr R 13 = zw 0)
    /\ (forall r : reg, reg_in r [11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y G HDI HRG EG HG Hp.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_pending C40.
  pose proof (fields_nth DPImg.psegs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  unfold pend_pc. destruct (Z.eqb_spec (ds_pending Y) 0) as [Hz|Hz].
  - rewrite Hz in C40.
    runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 100%nat
      [false] [RVal (ELit 0); RVal (EVar 36)] [(36%nat, 2 ^ 64 - 79)] [G].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; repeat split; (reg1 HR Hfr)|]. (fr_weak Hfr).
  - runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 100%nat
      [true] [RVal (EVar 36)] [(36%nat, 2 ^ 62)] [ds_pending Y].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; lia|]. (fr_weak Hfr).
Qed.

(** the string's byte at gzindex, read through DI's current memory *)
Lemma gz_str_byte : forall m1 m Y P l i,
  DI m1 m Y -> Defl6x_1p.gzx_str (Some l) P m1 -> disj_franges gzx_regions P (Z.of_nat (Defl6x_1p.nul_len l) + 1) ->
  0 <= i <= Z.of_nat (Defl6x_1p.nul_len l) ->
  cell DPImg.psegs m (P + i) 1 (buf_get l i) /\ 0 <= buf_get l i < 256 /\ 0 < P /\ P + i < 2 ^ 64.
Proof using .
  intros m1 m Y P l i HDI (P0 & P1 & Cs & Bs) Hd Hi.
  pose proof (Cs i ltac:(lia)) as Ci. rewrite Z.mul_1_l in Ci.
  split; [| split; [apply Bs; lia | lia]].
  apply (gzx_cell_m m1 m Y) in Ci; [exact Ci | exact HDI | eapply Defl6x_1p.disj_sub; [exact Hd | lia | cbn; lia] | lia | cbn; lia].
Qed.

(** +0x9e0, the byte copy (a1 = gzhead, a2 = beg, a3 = pending): gzindex++, put_byte(name[gzindex]); a NUL ends the
    loop at +0xaec, else back to the head +0xa10 *)
Definition nm_copy_pc (l : list Z) (Y : deflate_state) : word :=
  if buf_get l (ds_gzindex Y) =? 0 then ((waddr! (AddrP.f_deflate + 0xa94)) : word)
  else ((waddr! (AddrP.f_deflate + 0x9c0)) : word).

Lemma nm_copyp : forall regs m1 m Y beg G E N C h l,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 11 = zw G -> getr regs 12 = zw beg -> getr regs 13 = zw (ds_pending Y) ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_name h = Some l ->
  0 <= ds_gzindex Y <= Z.of_nat (Defl6x_1p.nul_len l) -> 0 <= ds_pending Y -> ds_pending Y + 1 <= PBL ->
  0 <= beg < 2 ^ 31 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x990)) : word) m s6p_rom) (mkst R (nm_copy_pc l Y) M s6p_rom)
    /\ DI m1 M (put_byte (set_gzindex Y (ds_gzindex Y + 1)) (buf_get l (ds_gzindex Y)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS R /\ getr R 12 = zw beg
    /\ (forall r : reg, reg_in r [11; 13; 14; 15; 16]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  ltac2:(KReplay.run1z (kr_t_Defl6x_2np ()) [] "#?,Ip%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&!sX$@O1S1AO1S1BpB1000S1CQ1Cg003ng005NS1DQ!s%-g005lg007DS1EQ1DO1g007dS1Fp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg008mS1Gg00:<S1Hf9f8f7O<g00;LS1I!s],5flush!s[$f;O5g00<WS1J!u<%=1S1Kf<g00>2S1LQ!vF$>US1MQ11Q!vY%NO1S1Og00?3S1Pg00?OS1QQ15Q1OO2dO3O2g00@2S1Rf7O1O3Q!t+$Q1Kf=Q!sz$Q1M!w-'1!w1+SO1S1TO1S1UQ1PQ!sx&U!sx&Q1Rf9!ss1>!ss-1Q!sf%VO1S1W!sf-W!sf,g00A6S1Xf;O1!sp+Dg00BQf<O1f:O3g00CkS1Yf?f;f:!vb&6g00E;S1Z!wA:f<!sS'O:!sz$?Q!x-&O1S1[g00FKS1\f9!x?$G`S1]!sG'f8O2!tD$HBS1^g00H]S1_g00I9S1`g00IWS1af@O1O2Q1_Q!s2%g00K2S1bg00KRS1c!v7$1O2!sJ&`Q1XfA!sY&g00L`S1dQ1XfBO1!vK$3O1!wi$M=S1eg00MZS1f!uF$!sG&!{\$gO2S1hO2Q1^!s}%fBO2S1ig00O9S1jfBg00OUS1k!x='!x7&l!wX'!s%+!s?&mO1S1nO1S1oO1S1pO2S1qO2O2f6Q1YfFfBfAf@f?f>O6!tD$jQ1`fC!tQ,dfC!yQ-!s%%!zQ$rO1S1sO1S1t!t9%uO2Q1kQ!tZ&!}h$vO2S1w!ss&!xh&P2S1x!s{&!}j$yO2Q1`O3Q!wT$PRS1zg00QTS1{fGfCg00R[S1|Q!s%'g00S:S1}!tD%~O1S20O1S21Q1xg00SYS22f?O1!t[-:O1S23O2S24O2O5!t]$^!wp%TnQ1qO1S25Q!s]%O2Q1j!s2&Q!vJ%!sS$zQ1{fG!v/&!u&$!ta,Q21O1S26O1S27O1S28O1S29g00UKS2:!s}$!tD,Q1`Q!s;&!t:%!s2$Q1w!t:9MQ!w,$2;O2Q!u['V`S2<!s\$!uH-!s\32Q!~:$2=O1S2>O2Q29fB!tV,iQ1jfB!tE;23!t=$g00X3S2?!u97?!u9-?!t[,!u99tO1S2@!tS%A!sp1fAO2S2AQ1jfA!t]&S2B!uI;!s%%mO1S2C!xq$2DO1S2E!t%%@!t%2@O2S2FQ1jf@!w#?!#5o'8!~5$!s}$G!w6-YMS2H!w63!t2$25Q!s@%!v#&H!yN1g00ZbS2Ig00\0S2Jf?O1!}|$]FS2K!vV'!}s3!s%8oO1S2L!tn'!s$/S2MO1S2NO2fGO4!tD%]dS2OQ1\!t?$AfGO3Q2Og00_2S2P!s;$@fGO3O2!s$Gg00`JS2QQ1>Q1>Q2QQ1C!s%$^g00`dS2RQ1{g00agS2Sp,2fxfKQ1LQ1<!v|1!s%%2!uT72Q1n!uR7!uZ,TQ1PO3S2UfIg00bhS2VO5Q!t>'1g00d3S2WfAfHO2f0Q2VO5O3!wm$!#=dFQ1GQ1HfJf0g00eNS2Xg00fgS2YfHQ1dQ1afH!#7s-!v4$hCS2ZfA!sC&!vK$<!t@$!#>;91O5S2[!sH$!#<A&1!#<A&U!uV&\O2S2]Q1RfG!#;y$6Q15O1S2^Q1Jg00iXS2_g00j8S2`!t|$k?S2aQ2^!sp'O!sp&bQ!s=0W!s=&c!s=1MQ2CO1!sB$!s?31n!s?;9O1S2d!sB$g00k_S2eQ2^O1O3!s$'S2f!vA$l?S2gO3S2h!uj,3f1O2S2iQ1KfMf1O2O3!#C5$i201rpB1120!z:'i211MpB0121O2i221R!s3$2!xR$!#:M$E!#:M-FQ!#:$$!#9m-Q1xfFQ!#9`-!~a&JfF!~B%Q22fB!~=:!s@$!#8e'B!#8e5J!tG&yO2Q29Q2:!sX$!#8@3!sm,!s2$!#4?3!sm&!#88+Q2<!td3!sO0!#7{%E!#5K1!v-$jfE!#6K'j!sa5!#8,$Q2?!ty7?!ty-?!tP,!ty6!#7x%D!tP2DO2S2kQ1jfD!tS+l!sd5!#7[%C!sd2C!u6%C!sa+m!sa5!#7D'Q2H!x$<H!u>-H!x$22IQ2JfBO1fEQ!#70$!sl$NO2fJO4!sH$OQ1\!sH$DfJO3Q2OQ2P!s6$CfJ!#69J!uL'dfG!zW:G!zW7KfG!zW,C!zW<C!zW-C!zW6K!tG&!zW,C!zW7!sm,!s2$!zW4!sm&!zW1C!zW6!sO'!zW&F!xG2F!xG%F!t/<!zT,!tv6?!tv-?!tM,!sm6@!{~0!{e/!sH'E!zv0!zZ/!sH'!yw0!wH;H!ta-H!wH2!yw%CO1fF!yw&C!yw'K!yw/CO1fEfK!yw+C!z/$K!ywIQ!#='6Q2RQ1{!#;a'OQ2UfMQ!#;u0Q2WfEfL!#;p]Nf0Q2XQ2YfL!#;f%L!#;f0Q2ZfE!s>&!t|$<!tj$!#;E,!#;,$KO1O3Q2^Q!#8q'!#8h$Q!#8h-!#8c0!#8^&!#8Y-!|s$I!|s:J!|s7NfJ!|s,F!|s<F!|s-F!|s6NQ1d!t/'!|s%F!|s7!sm,!s2$!{j4!sm&!|s1F!|s6!sO'!|s&I!|s2I!|s%I!#6<'n!sa5!|v,!ty6?!ty-?!tP,!ty6!|v&H!tP2H!tP%H!tP+o!sa5!}7&G!sa2G!sa%G!v<<!}M0!wz;H!u8-H!wz2!}M%FO1fI!}M&F!}M'N!}M/FO1fHfN!}M+FO1fGfN!}MJ1!z:-K!z:7OfK!z:,G!z:<G!z:-G!z:6OQ1d!t/'!z:%G!z:7!sm,!s2$!v|4!sm&!z:1G!z:6!sO'!z:&J!x,2J!x,%J!t/<!z7,!tv6?!tv-?!tM,!sm6@!{a0!{H/!sH'E!zY0!z@/!sH'!y`0!wH;H!ta-H!wH2!y`%GO1fJ!y`&G!y`'O!y`/GO1fIfO!y`+G!yp$O!y`G!#8,FSQ2UfQ!#8,5IfP!#8,]R!#8,'P!#8,%P!#8,4I!s>&!t|$!#8,9O!#8,9U!#8,P!|\'M!|\7RfN!|\,J!|\<J!|\-J!|\6RQ1dfN!|\/J!|\7!sm,!s2$!{S4!sm&!|\1J!|\6!sO'!|\&M!|\2M!|\%M!t/<!|\,!tv6?!tv-?!tM,!sm6!|\&L!tM2L!tM%L!tM<!|r&K!s^2K!s^%K!s^<!}00!wt;H!u5-H!wt2!}0%JO1fM!}0&J!}0'R!}0/JO1fLfR!}0+JO1fKfR!}0GfBQ!#hL<OfNfMfLfKO:!u$$!#ma%l_S2pg00m6S2q!s<%O2S2rg00mVS2s!s9%f1f0O4g00n6S2tO3S2ug00oGS2vg010Q!tC:O5S2wQ1dfSf2O2f1!#S9+31w!|M$3i241o!s1$!#[K$11cS2x!|I%fO!|A$O1Q2vQ2wfP!vW&M!vW&!su'!uF$!#jH$!s_$[Q1\!sK$!#j`,0O2S2yO3!sq+1dQ1bQ1cf1O1!#3'-S2z!tu,51l!tj$5!t-22P!tS%!sw,OQ!s^,!sY%O!#5bIXQ2UfV!#5b5NfU!#5b]W!#5b'U!#5b%U!#5b4N!s>&!yV$!#5b9T!#5b9Z!#5bPDQ1DQ2u!vM%Q1dfU!y&1!x}%!xx+Q!xs+R!xs1S!xs&P!xsGP!wk1S!wk4!xF5!sY2R!xF8fHQ1YfXfTfSfRfQfP!#nH-U!#3F%_!u\$!#IS9U!#8a6YfU!#8a+Q!#8a;Q!#8a,Q!#8a5Y!tG&!#8a+Q!#8a6!sm,!s2$!#5Q3!sm&!#8a0Q!#8a5!sO'!#8a%T!#6Z1T!#6Z$T!t/<!#8a+!tv6?!tv-?!tM,!sm6!#8a%S!tM2S!tM%S!tM<!#8a%R!s^2R!s^%R!s^<!#8a/!wt;H!u5-H!wt2!#8a$QO1fT!{;&Q!#8a&Y!#8a-QO1fSfY!#8a'QO1fRfY!#ZmK!#43E]Q2Uf[!#435SfZ!#43]\!#43'Z!#43%Z!#434S!s>&!t|$!#439Y!#439_!#43P!}V$WO!}V-X!}V:X!}V7\fX!}V,T!}V<T!}V-T!}V6\!tG&!}V,T!}V7!sm,!s2$!zF4!sm&!}V1T!}V6!sO'!}V&W!{O2!v-$jfW!#RY'{!sa5!}Y,!ty6?!ty-?!tP,!ty6!}Y&V!tP2V!tP%V!tP+|!sa5!}\&U!sa2U!sa%U!v<<!}\0!wz;H!u8-H!wz2!}\%TO1fW!}\&T!}\'\!}\/TO1fVf\!}\+TO1fUf\!#eKTY!zQ:Y!zQ7]fY!zQ,U!zQ<U!zQ-U!zQ6]!tG&!zQ,U!zQ7!sm,!s2$!w;4!sm&!zQ1U!zQ6!sO'!zQ&X!xD2X!xD%X!t/<!zN,!tv6?!tv-?!tM,!sm6@!{x0!{_/!sH'E!zp0!zW/!sH'!yw0!wH;H!ta-H!wH2!yw%UO1fX!yw&U!yw']!yw/UO1fWf]!yw+U!z/$]!#eKlaQ2Uf_!#8S5Wf^!#8S]`!#8S'^!#8S%^!#8S4W!s>&!t|$!#8S9]!#8S9c!#eKU[!|s:\!|s7`f\!|s,X!|s<X!|s-X!|s6`Q1d!t/'!|s%X!|s7!sm,!s2$!{j4!sm&!|s1X!|s6!sO'!|s&[!|s2[!|s%[!#6t'}!sa5!|v,!ty6?!ty-?!tP,!ty6!|v&Z!tP2Z!tP%Z!tP+~!sa5!}7&Y!sa2Y!sa%Y!v<<!}M0!wz;H!u8-H!wz2!}M%XO1f[!}M&X!}M'`!}M/XO1fZf`!}M+XO1fYf`!#eKU]!z:7af]!z:,Y!z:<Y!z:-Y!z:6aQ1d!t/'!z:%Y!z:7!sm,!s2$!v|4!sm&!z:1Y!z:6!sO'!z:&\!x,2\!x,%\!t/<!z7,!tv6?!tv-?!tM,!sm6@!{a0!{H/!sH'E!zY0!z@/!sH'!y`0!wH;H!ta-H!wH2!y`%YO1f\!y`&Y!y`'a!y`/YO1f[fa!y`+Y!yp$a!#eKjeQ2Ufc!#8,5[fb!#8,]d!#8,'b!#8,%b!#8,4[!s>&!t|$!#8,9a!#8,9g!#eKX_!|\7df`!|\,\!|\<\!|\-\!|\6dQ1df`!|\/\!|\7!sm,!s2$!{S4!sm&!|\1\!|\6!sO'!|\&_!|\2_!|\%_!#6F&30!sa5!|_,!ty6?!ty-?!tP,!ty6!|_&^!tP2^!tP%^!tP+1!sa5!|x&]!sa2]!sa%]!v<<!}60!wz;H!u8-H!wz2!}6%\O1f_!}6&\!}6'd!}6/\O1f^fd!}6+\O1f]fd!}6H!u++efa!yx,]!yx<]!yx-]!yx6eQ1dfa!yx/]!yx7!sm,!s2$!vb4!sm&!yx1]!yx6!sO'!yx&`!wk2`!wk%`!t/<!yu,!tv6?!tv-?!tM,!sm6@!{G0!{-/!sH'E!z?0!y~/!sH'!yF0!wH;H!ta-H!wH2!yF%]O1f`!yF&]!yF'e!yF/]O1f_fe!yF+]!yV$e!yFE!#7TFiQ2Ufg!#7T5_ff!#7T]h!#7T'f!#7T%f!#7T4_!s>&!t|$!#7T9e!#7T9k!#7TP!x$$gfc!|B,_!|B<`!|B-`!|B6hQ1dfd!|B/`!|B7!sm,!s2$!{94!sm&!|B1`!|B6!sO'!|B&c!|B2c!|B%c!#5j'!t26!|E,!ty6?!ty-?!tP,!sm6!|E&b!tP2b!tP%b!tP+3!sa5!|^&a!sa2a!sa%a!v<<!|t0`!|t<!u8,H!wz2!|t%`O1fc!|t&`!|t'h!|t/`O1fbfh!|t+`O1fafh!|tF!tY02fa!yU-a!yU6iQ1dfe!yU/a!yU7!sm,!s2$!v?4!sm&!yU1a!yU6!sO'!yU&d!wH2d!wH%d!t/<!yR,!tv6?!tv-?!tM,!sm6@!z|03!sH6E!yt0!y[/!sH'!x{0a!x{<!ta,H!wH2!x{%aO1fd!x{&a!x{'i!x{/aO1fcfi!x{+a!y3$i!x{C!#6oFmQ2Ufk!#6o5cfj!#6o]l!#6o'j!#6o%j!#6o4c!s>&!t|$!#6o9i!#6o9o!#6oP!{w-c!{w-c!{w6lQ1dfh!{w/d!{w7d!{w-d!{w6!sm&!{w1d!{w6!sO'!{w&g!{w2g!{w%g!#4|'4!sa5!{z,!ty6?!ty-?!tP,!ty6!{z&f!tP2f!tP%f!tP+!u36!|;&e!sa2e!sa%e!v<<!|Q0d!|Q<!u8,!sL%!|Q3dO1fg!|Q&d!|Q'l!|Q/dO1fffl!|Q+dO1fefl!|QD!u$+mQ1dfi!y,/e!y,7e!y,-e!y,6!sm&!y,1e!y,6!sO'!y,&h!vx2h!vx%h!t/<!y&,!tv6?!tv-?!tM,!sm6@!zT0!z;/!sH'E!yL03!u96!xS0e!xS<!ta,!sL%!xS3eO1fh!xS&e!xS'm!xS/eO1fgfm!xS+e!xc$m!xSA!#5|FqQ2Ufo!#5|5gfn!#5|]p!#5|'n!#5|%n!#5|4g!s>&!t|$!#5|9m!#5|9s!#EmUoQ1dfk!{O/g!{O7h!{O-h!{O6pQ1dfl!{O2h!{O6!sO'!{O&k!{O2k!{O%k!#4+'6!sa5!{R,h!{R7!ty,?!tP,!ty6!{R&j!tP2j!tP%j!tP+7!sa5!{k&i!sa2i!sa%i!v<<!|%0h!|%<!u8,!sL%!|%3hO1fk!|%&h!|%'p!|%/hO1fjfp!|%+hO1fifp!|%B!vg0:fi!xb-i!xb6qQ1dfm!xb2i!xb6!sO'!xb&l!vU2l!vU%l!t/<!x_,i!x_7!tv,?!tM,!sm6@!z10!yp/!sH'E!y%0!xh/!sH'!x00i!x0<!ta,!sL%!x03iO1fl!x0&i!x0'q!x0/iO1fkfq!x0+i!x@$q!x0?!#51FuQ2Ufs!#515kfr!#51]t!#51'r!#51%r!#514k!s>&!t|$!#519q!#519w!#D/U!{+%k!{+-k!{+6tQ1dfp!{+2l!{+6!sO'!{+&o!{+2o!{+%o!#3>'8!sa5!{/,l!{/7l!{/-l!{/6!sm'!{/&n!tP2n!tP%n!tP+9!sa5!{H&m!sa2m!sa%m!v<<!{^0l!{^<!u8,!sL%!{^3lO1fo!{^&l!{^'t!{^/lO1fnft!{^+lO1fmft!{^@!t|+uQ1dfq!x:2m!x:6!sO'!x:&p!v,2p!v,%p!v,4!s^'!x7,m!x77m!x7-m!x76!sm'@!ya0!yH/!sH'E!xY0!x@/!sH'!w`0m!w`<!ta,!sL%!w`3mO1fp!w`&m!w`'u!w`/mO1fofu!w`+m!wp$u!w`=!#4>FyQ2Ufw!#4>5ofv!#4>]x!#4>'v!#4>%v!#4>4o!s>&!t|$!#4>9u!#4>9{!#BIUwQ1dfs!z\2o!z\6xQ1dft!z\+s!z\2s!z\%s!~F+:!sa5!z_,p!z_7p!z_-p!z_6!sm'!z_&r!tP2r!tP%r!tP+;!sa5!zx&q!sa2q!sa%q!|i4!s^'!{60p!{6<!u8,!sL%!{63pO1fs!{6&p!{6'x!{6/pO1frfx!{6+pO1fqfx!{6>!tz+yQ1dfu!wg+t!uZ2t!uZ%t!uZ4!s^'!wd,q!wd7q!wd-q!wd6!sm'@!y60!xu/!sH'E!x-0!wm/!sH'!w50q!w5<!ta,!sL%!w53qO1ft!w5&q!w5'y!w5/qO1fsfy!w5+q!wE$y!w5;!#3CF}Q2Uf{!#3C5sfz!#3C]|!#3C'z!#3C%z!#3C4s!s>&!t|$!#3C9y!#3C8p+01@!#3FU{Q1dfw!z4+v!z42w!z4%w!}K+<!x\,|Q1dfx!z7/t!z77t!z7-t!z76!sm'@!tP9v!tP%v!tP+=!sa5!zP&u!sa2u!sa%u!|A4!s^'!zf0t!zf<!u8,!sL%!zf3tO1fw!zf&t!zf'|!zf/tO1fvf|!zf+tO1fuf|!zf<!u</x!u<%x!u<4}Q1dfy!wF/u!wF7u!wF-u!wF6!sm'!wF&w!~5&<!sH5E!wh0!wO/!sH'!vo0u!vo<!ta,!sL%!vo3uO1fx!vo&u!vo'}!vo/uO1fwf}!vo+u!w#$}!vo9!~UFp+01BQ2U!|U$!~[6wf~!~[]p+01A!~^+~!~^&~!~^5w!s>&!u,$!~^:}!~^=D!#L>Wfz!yw%z!|p+>!xG+!u0$Q1df|!y}/x!y}7x!y}-x!y}5!sp/!z$&z!y^&!t=9!z'&y!~22y!t{%y!{t3!sa/!zD0x!zD<!u$,!sL%!zD3xO1f{!zD&x!zD&!t5$!zG/xO1fz!s<%!zJ'xO1fy!s9&O!zM7!u&/BQ1df}!v|/y!v|7y!v|-y!v|9!sp'!v|&{!vW2{!vW%{!vW7!sa'E!w_?!sK'!v|0y!v|<!u$,!sL%!v|3yO1f|!v|&y!v|-B!v|/yO1f!tK%!v|+y!w7'B!v|7!~IJF!~I&D!~I6!t>$C!~LaE!~L'!sr$!~O%!s}%!~R4{!sA,!u9$!~U9!ug%!~X<H!#>8T!uu%1dp!#5H$!z>,{!z>7|!z>-|!z>9E!ss&A!zA+~!zA2~!zA%~!#3o'?!sg;!zG&}!sg2}!sg%}!{&7!sd-!z`0|!z`<!uJ,!sL%!z`3|O1!v;&K!um+!zc&E!zc/|O1f~!s<%!zc'|O1f}!s9&O!zc5!v{2}!v{-}!v{9F!uT&B!v{'!th$!v=1!s9%2Q1j!u,%!vC6!sm-E!wj0!wQ2!sN-!vk0}!vk<!u:,!sL%!vk3}!vk%A!vk&}!vk-F!vk/!sN&@!s?%!vn'}!w%'F!vn5!~QJJ!~Q&H!~Q5!t?+G!~TaI!~T/G!~T,G!~T4!t@$!sD,O!~WAF!~W=L!#cIY?!tP$!z6,!s5&!z97I!xz&E!z9/C!z95C!z9+!%Mb'3@!sp;E!sp+B!sp5B!sp+B!{'7!sm-!z[/p+01A!z^;!sC&!za'!sR'!zd2!s=&p!#8h$K!v6&A!zj-I!zj-!sT-C!sB%!zm&!s?-B!s?&O!~a7!uG'J!uG&F!w$/D!v65D!v6+D!v67!sm-E!wo3!wP2!sQ-!va3B!va?B!va1B!va9B!ur%E!va,B!va-J!va2!sT&D!sB%!va-B!vz-!%Ra3!~TJN!~T&L!~T9!tC$K!~TaM!~T/K!~T,K!~T8D!sD,O!~TAJ!~T=P!#>,XL!xd&H!y~/F!y~5G!y~+G!y~7M!sm&I!y~/!sm6F!sm+F!smB!zB3E!zB?E!zB1E!zB9E!yS%H!zB,E!zB-M!zB2!sT&G!sB%!zB-!s?&F!s?&!zB1g012<!yBFp+01N!sh$p!wL-!%LA$S3A!v`&!uD$Dg013M!sn>!uS$I!sV+!u$$FQ2@Q1yQ3Af|g014_S3BQ1JQ2rQ!%8V&Q1`Q1gO4!s7,!sY$O4S3CO3g0159S3D!s[4y!sJ$Q3CO3S3EQ!sH52;!s}%!sH%F!sH7>!sj/G!sH73!sj/H!sH,3C!s:&I!s\7E!s~,!sE7G!s{,g015SS3JO2O2S3KO2S3LO2S3MO2S3NO2S3OO2Q3BQ3EQ3O!s/$FQ3N!s/$GQ3M!s/$HQ3Lg0160Q3IQ3Kg016JS3P!tv%O2!%hZ+O3Q2p!u5&2tO3eQ1Pg016dS3Q!th$eg017@S3RO1Q1EQ3RO1g017lS3SQ!#Tr$S3Tg018JS3U!&+V%18hS3Vg019LS3W!s;':7S3Xg01:VS3YQ3Yg01;6S3Zg01;VS3[Q!yf$<AS3\!s1&dS3]!v@$3O2S3^g01=GS3_!y#%O2S3`O3S3ag01=jS3bQ3aO4g01>QS3cO7g01?1Q!tN&Q3ZO2S3dg01?Sf0f2Q3PQ2_g01@ES3eO2S3f!w\$!s9$ef0f2O2Q3eO!sY$A!v&$1`f1O3O4S3gi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129!sr$!$b^$df0!uA&hQ3hO3pB1129f0!}1$O1i2:7__arith!so$:i2;;liafast_de!t;%;O@Q1PQ!wv'Q!wq/Q3TQ!w],B0S3i!v0,XQ!wN$Q3ZQ3V!s=9[Q1DQ!w8%1`O2S3jg01BTS3kQ3^O4Q3cO7S3lg01C;S3mQ3YO1!ssBjg01C]S3n!wu$!sh&oO8Q3dQ3g!vo%!vc%!vZ%!vR%S3p!tS$jQ1`f0O2S3q!#DL%1df1!vb&rO2S3s!#9_,9S3t!vk&fuO2!vb%!vS%!vQGQ!vLX\!s+$^!vU'uO2O3Q3ng01DDS3u!vp-lO2S3vQ1<O3S3w!v'+xQ!vhI!t7%a!st'yO2S3yO3S3zQ3nQ!sw-{!v|C!sf$_!zM%!${7'S3|!s;%Q3r!$jC%!s<$}!w#/!v|'q!v|3!s_%AQ1bQ29O1S3~!sg&ef1OB!#<G-!#9J+O5f~Q1Yp+01Op+0!#>}$!#9:2!%A:,!|4%2!#=^&d!s6$!$}H8!sA&!$lY3p+01P!sC%!#=j%2!tY%!#=j8!sC'!#=j%!sR+!#=j+!s|,!t_,!$>X'!sd'!#?d/!s>-!s|%!s5'!#?n6!s|,!#|3/!u&6!sX6>!#A7'K!#A74K!#A7'K!tGB!#Yt'!uE:?!uE1?!tk0!s|<!#Ck+J!tk5J!tk+J!tkB!#Ck+I!sm5I!sm+I!smB!#Ck2H!#Ck>H!#Ck0H!#Ck8H!#B|$K!#Ck+H!#Ck,P!#Ck1!sT&!s`$P!#Ck-!s?&I!s?&!#Ck0!s$;!#KGIT!#KG%R!#KG8!t[$Q!#KG`S!#KG-Q!#KG+Q!#KG7J!sD,!u?$!#KG<P!#KG<V!%CDTp+01NO!#3`0O!#3`<O!#3`9S!sC%!#3`-K!#3`>K!#3`0K!#3`8S!t_,!#3`/K!#3`9K!#3`0K!#3`8!s|,!#3`3K!#3`8!sX-!#3`+N!}+5N!}++N!#Yb&40!sp;!#3c/K!#3c9K!#3c0K!#3c8!s|-!#3c+M!tn5M!tn+!%b-&S41!sp;!#3f+L!sp5L!sp+L!w%B!#3f2K!#3f>K!#3f0K!#3f8K!~w%N!#3f+K!#3f,S!#3f1!sT&M!sB%!#3f,!s?&L!s?&O2!s$G!u|'!uU$P!|7=P!|7:T!sC%!|7/L!|7?L!|71L!|79T!t_,!|70L!|7:L!|71L!|79!s|,!|74L!|79!sX-!|7,O!yU5O!yU+O!tGB!|40L!|4:L!|41L!|49!s|-@!}|3!}]2!sQ-E!|_3!|@2!sQ-!{Q3L!{Q?L!{Q1L!{Q9L!zb%O!{Q,L!{Q-T!{Q2!sT&N!sB%!{Q-L!{j-T!{QI!#<7IX!#<7%V!#<78!tY$U!#<7`W!#<7-U!#<7+U!#<77N!sD,!u?$!#<7<T!#<7<Z!%G$Tp+01R!~n=S!~n:!vD$S!~n0O!~n?O!~n1O!~n9W!t_&S!~n2O!~n:O!~n1O!~n9!s|,!~n4O!~n9!sX-!~n,R!~n5R!~n+!%aU&S4!tJ<!~q0O!~q:O!~q1O!~q9!s|-!~q,Q!tn5Q!tn+Q!tn+3!sp;!#38+P!sp5P!sp+P!w%B!#3T2O!#3T>O!#3T0O!#3T8O!~e%R!#3T+O!#3T,W!#3T1!sT&Q!sB%!#3T,!s?&P!s?&O2!s$E!t~$!{u-T!{u:X!sC%!{u/P!{u?P!{u1P!{u9X!vt&T!{u2P!{u:P!{u1P!{u9!s|,!{u4P!{u9!sX-!{u,S!y;5S!y;+S!tGB!{r0P!{r:P!{r1P!{r9!s|-@!}b34!sQ<E!|E3!{~2!sQ-!{73P!{7?P!{71P!{79P!zH%S!{7,P!{7-X!{72!sT&R!sB%!{7-P!{P-X!{7G!#;cI\!#;c%Z!#;c8!tW$Y!#;c`[!#;c-Y!#;c+Y!#;c7R!sD,!u?$!#;c<X!#;c<^!%J^Wp+01V!~T:[p+01W!~T0S!~T?S!~T1S!~T9[!z9&W!~T2S!~T:S!~T1S!~T9!s|,!~T4S!~T9!sX-!~T,V!~T5V!~T+!%l#'44!sp;!~W0S!~W:S!~W1S!~W9!s|-!~W,U!tn5U!tn+!%m4&S4!u`<!~v,T!sp5T!sp+T!w%B!#3:2S!#3:>S!#3:0S!#3:8S!~K%V!#3:+S!#3:,[!#3:1!sT&!}}$[!#3:-!s?&T!s?&O2!s$C!uY0!t&$X!{X0T!{X?T!{X1T!{X9\!vW&X!{X2T!{X:T!{X1T!{X9!s|,!{X4T!{X9!sX-!{X,W!xv5W!xv+W!tGB!{U0T!{U:T!{U1T!{U9!s|-@!}E3!|~2!sQ-E!|$34!ui<!zr3T!zr?T!zr1T!zr9T!z'%W!zr,T!zr-\!zr2!sT&V!sB%!zr-T!{3-!%vGE!#;+I`!#;+%^!#;+8!tU$]!#;+`_!#;+-]!#;++]!#;+7V!sD,!u?$!#;+<\!#;+<b!$1CX^p!#>-$!~7-V!~7?W!~71W!~79!#Po&[!~72W!~7:W!~71W!~79!s|,!~74W!~79!sX-!~7,Z!~75Z!~7+!%nJ'46!sp;!~:0W!~::W!~:1W!~:9!s|-!~:,Y!tn5Y!tn+!%oW&S47!sp;!~Y,X!sp5X!sp+X!w%B!~u3W!~u?W!~u1W!~u9W!~-%Z!~u,W!~u-_!~u2!sT&!|R$_!~u/!s?&X!s?&O!~s@!uW&!{+1X!{+1X!{+9`!v'&\!{+2X!{+:X!{+1X!{+9!s|,!{+4X!{+9!sX-!{+,[!xJ5[!xJ+[!tGB!{%0X!{%:X!{%1X!{%9!s|-@!|q3!|R2!sQ-E!{T3!{52!sQ-!zF3X!zF?X!zF1X!zF9X!yW%[!zF,X!zF-`!zF2!sT&Z!sB%!zF-X!z_-!%x>C!#:;Id!#:;%b!#:;8!tS$a!#:;`c!#:;-a!#:;+a!#:;7Z!sD,!u?$!#:;<`!#:;<f!%QZZ!tP$!}c1Z!}c9c!yH&_!}c2[!}c:[!}c1[!}c9!s|,!}c4[!}c9!sX-!}c,^!}c5^!}c+!%pC'48!sp;!}f0[!}f:[!}f1[!}f9!s|-!}f,]!tn5]!tn+!%qP&S49!sp;!~,,\!sp5\!sp+\!w%B!~I3[!~I?[!~I1[!~I9[!}Z%^!~I,[!~I-c!~I2!sT&]!sB%!~I-!s?&\!s?&O!~IA!uU/d!uU&`!zV2\!zV:\!zV1\!zV9!s|,!zV4\!zV9!sX-!zV,_!wt5_!wt+_!tGB!zS0\!zS:\!zS1\!zS9!s|-@!|C3!{|2!sQ-E!z~3!z_2!sQ-!yp3\!yp?\!yp1\!yp9\!y%%_!yp,\!yp-d!yp2!sT&^!sB%!yp-\!z1-!%yaA!#99Ih!#99%f!#998!tQ$e!#99`g!#99-e!#99+e!#997^!sD,!u?$!#99<d!#99<j!#LNXf!xr&b!}52^!}5:_!}51_!}59g!s|&c!}55_!}59!sX-!}5,b!}55b!}5+!%ql'4:!sp;!}80_!}8:_!}81_!}89!s|-!}8,a!tn5a!tn+!%ry&S4;!sp;!}W,`!sp5`!sp+`!w%B!}s3_!}s?_!}s1_!}s9_!}+%b!}s,_!}s-g!}s2!sT&!{'$g!}s/!s?&`!s?&O!}s?1!z&4`!z&1`!z&9h!v#&d!z&5`!z&9!sX-!z&,c!wH5c!wH+c!tGB!z#0`!z#:`!z#1`!z#9!s|-@!{o3!{P2!sQ-E!zR3!z32!sQ-!yD3`!yD?`!yD1`!yD9`!xU%c!yD,`!yD-h!yD2!sT&b!sB%!yD-`!y]-!%z^?!#87Il!#87%j!#878!tO$i!#87`k!#87-i!#87+i!#877b!sD,!u?$!#87<h!#87<n!%WuZ!tP$!|a1b!|a9k!yD&g!|a5c!|a9!sX-!|a,f!|a5f!|a+!%s''4<!sp;!|d0c!|d:c!|d1c!|d9!s|-!|d,e!tn5e!tn+!%t8&S4=!sp;!}',d!sp5d!sp+d!w%B!}G3c!}G?c!}G1c!}G9c!|X%f!}G,c!}G-k!}G2!sT&e!sB%!}G-!s?&d!s?&O!}G=!uQ/l!uQ&h!yT5d!yT9!sX-!yT,g!vr5g!vr+g!vr7!sm-!yQ0d!yQ:d!yQ1d!yQ9!s|-@!{A3!zz2!sQ-E!y|3!y]2!sQ-!xn3d!xn?d!xn1d!xn9d!x#%g!xn,d!xn-l!xn2!sT&f!sB%!xn-d!y/-!%{G=!#75H20!#75%n!#758!tM$m!#75`o!#75-m!#75+m!#757f!sD,!u?$!#75<l!#75;22!#HFXn!xn&j!|35f!|39o!sX&k!|3/j!|35j!|3+!%t6'4>!sp;!|60g!|6:g!|61g!|69!s|-!|6,i!tn5i!tn+!%uC&S4?!sp;!|U,h!sp5h!sp+h!~m7!sm-!|q3g!|q?g!|q1g!|q9g!|&%j!|q,g!|q-o!|q2!sT&i!sB%!|q-!s?&h!s?&O!|q;!uO-20!uO&l!xx/k!v>5k!v>+k!v>6!sm/!xu0h!xu:h!xu1h!xu8!s|/@!ze3!zF1!sQ/E!yH3!y%1!sQ/!x:3h!x:?h!x:1h!x:9h!wK%k!x:,h!x:,20!x:2!sT&j!sB%!x:-h!xS,20!x:;!#6'I4!#6'$22!#6'8!tK$1!#6'_23!#6',21!#6''21!#6'7j!sD,!u?$!#6';20!#6'<6!#6'W22!xl&n!{W/m!{W5n!{W+!%tw'4!%5h/23!sp&o!{Z2k!{Z:k!{Z1k!{Z9!s|-@!tn?m!tn+!%v+&S4A!sp;!{y,l!sp5l!sp+l!~97!sm-!|=3k!|=?k!|=1k!|=9k!{N%n!|=,k!|=-3!|=2!sT&m!sB%!|=-!s?&l!s?&O!|=9!uo2o!uo+o!uo74!uo%20!xN2l!xN:l!xN1l!xN9!s|-!xN,!%vV%!yw2!sQ-E!xy3!xZ2!sQ-!wk3l!wk?l!wk1l!wk9l!v|%o!wk,l!wk-4!wk2!sT&n!sB%!wk-l!x+-4!wk9!#5$I8!#5$%6!#5$8!tI$5!#5$`7!#5$-5!#5$+5!#5$7n!sD,!u?$!#5$<4!#5$<:!#T<Wp!#7d$!{0%2!#T2&S4B!y707!y7&3!{32o!{3:o!{31o!{39!s|-!{3+2!sw&!tO=!{3+20!#4<320!uA+0!}K7!sm-!{O3o!{O?o!{O1o!{O9o!z`$22!{O,o!{O-7!{O2!sT&!s'$7!{O/!s?&0!s?&O!{O7!uK/8!uK&4!wc120!wc9!s>$!wc,20!wc9!s|-!wc,2!w852!w8+2!w87!sm-E!xRB!sQ-!wc2!tr,!wc6!uF-!sR+!wc520!vt%3!wc+!s{%!wc&8!wc1!sT'!sB&!wc,!s?'1!s?&!wa6!#42H<!#42%:!#427!tG%9!#42`;!#42-9!#42+9!#42622!sD,!u?$!#42<8!#42<>!#B4X:!xh&6!{$22!{$:3!{$13!{$9;!s|&7!{$/5!{$55!{$+5!#5U'C!sp;!{',4!sp54!sp+4!{r7!sm-!{G33!{G?3!{G13!{G93!zX%6!{G,3!{G-;!{G2!sT&5!sB%!{G-!s?&4!s?&O!{G5!wV54!wV14!wV9<!uu&8!wV/6!vd56!vd+6!vd7!sm-E!xE3!w~2!sQ-!w734!w7?4!w714!w794!vH%7!w7,4!w7-<!w72!sT&6!sB%!w7-4!wP-<!w75!#3VI@!#3V%>!#3V8!tE$=!#3V`?!#3V-=!#3V+=!#3V76!sD,O!#3V@<!#3V<B!%bL]26!zT16!zT9?!y:&;!zT/9!zT59!zT+9!#3+'D!sp;!zW,8!sp58!sp+8!{F7!sm-!zs37!zs?7!zs17!zs97!z+%:!zs,7!zs-?!zs2!sT&!u@$?!zs/!s?&8!s?&O!#3&6!uG'@!uG&<!w$/:!v65:!v6+:!v67!sm-E!wo3!wP2!sQ-!va38!va?8!va18!va98!ur%;!va,8!va-@!va2!sT&:!sB%!va-8!vz-@!va3!~TJD!~T&B!~T9!tC$A!~TaC!~T/A!~T,A!~T8:!sD,O!~TA@!~T=F!#?+XB!xd&>!y~/<!y~5=!y~+=!~$+E!yV0C!sp&?!z%/!sp6<!sp+<!zp7!sm-!zE3;!zE?;!zE1;!zE9;!yV%>!zE,;!zE-C!zE2!sT&=!sB%!zE-!s?&<!s?&O!}~5!ug->!ug+>!ug7!%}u%2@!vV/=!}Y&E!sQ;!v:3<!v:?<!v:1<!v:9<!uK%?!v:,<!v:-D!v:2!sT&>!sB%!v:-<!vS-D!v:1!}WJH!}W&F!}W9!tA$E!}WaG!}W/E!}W,E!}W8>!sD,O!}WAD!}W=J!#Vi[@!yW+!%~m&S4F!y/0G!y/&C!yZ/!&#_%!sQ=!yZ3?!yZ??!yZ1?!yZ9?!xk%B!yZ,?!yZ-G!yZ2!sT&A!sB%!yZ-!s?&@!s?&O!|l3!uC'H!uC&D!un/A!#3z4A!v`+A!}97!sm-!v23@!v2?@!v21@!v29@!uC%C!v2,@!v2-H!v22!sT&B!sB%!v2-@!vK-H!v2/!|dJL!|d&J!|d9!t?$I!|daK!|d/I!|d,I!|d8B!sD,O!|dAH!|d=N!#;=X!%|I%2!%|t-2!&%e42!%}c'2!%}c62K!sm&G!yO5C!yO?C!yO1C!yO9C!x`%F!yO,C!yO-K!yO2!sT&E!sB%!yO-!s?&D!s?&O!|Y1!uc-E!uc+E!uc7!%ui%2H!uc5D!uc?D!uc1D!uc9D!tt%G!uc,D!uc-L!uc2!sT&F!sB%!uc-D!u|-L!uc,!|2JP!|2&N!|29!t=$M!|2aO!|2/M!|2,M!|28F!sD,!|2BL!|2=R!#9p[G!y$+!&#J62O!y$&K!y$5G!y$?G!y$1G!y$9G!x9%J!y$,G!y$-O!y$2!sT&I!sB%!y$-!s?&!wC%!y$-!u?/!%d/%2!%d/42!%d/>2!%d/02!%d/82!%c@$2!%d/+2!%d/,2!%d/1!sT'!s`$!%d/-!s?'I!s?&!{?P!%cg%2!%cg8!t;%!%cg`2!%cg-2!%cg+2!%cg72J!sD,!{?B!%cg<2V!#8KXR!x\&N!x\5J!x\?!%\}02!%\}82!%\6$2!%\}+2!%\},2!%\}1!sT'M!sB%!x\-!s?&L!s?&O!#7X1!tc+!%V702!%V782!%UH$2!%V7+2!%V7,2!%V71!sT'N!sB%!tc-L!t|-!%V7%!z?J!%Uo%2!%Uo8!t9%!%Uo`2!%Uo-2!%Uo+2!%Uo72N!sD,!z?B!%Uo<2Z!$qoY!t~$N!x$1N!x$9!%Mt$2!%Nc+2!%Nc,2!%Nc1!sT'Q!sB%!x$-!s?&P!s?&!t54!%Fr$2!%Ga+2!%Ga,2!%Ga1!sT'!v=$!%Ga-!s?'Q!s?&!y5L!%GA%2!%GA8!t7%!%GA`2!%GA-2!%GA+2!%GA72R!sD,!y5B!%GA<2!%GAP!wR+R!vc%U!wR,R!wR-Z!wR2!%?`$!v]%!%?y-!s?'T!s?&!x_&!s]'!%8K$2Vp+02!%8d-!s?'U!s?+!x/H!%8D%2!%8D8!t5%!%8D`2!%8D-2!%8D+2!%8D72V!sD,!x/B!%8D<2!%8DP!vz+V!va%X!v/$!vz/W!s?-_O3p!#Az$!+O{:!tk$p+02[p+0!uL%!ur$X!+P2,!+I&-p+02`!+I,H!t%$!+I0/p!vs$!z0+Z!z0&!so'!t?$!+I61!sN+!+H^'!sk&!+I<B!s_9\!+NbZp+02e!z>&c!z>9!v`$b!z>ad!z>/b!z>,b!z>8[!sD,!z>Ba!z>=!'wBQ!y#7b!y#M_!y#4`!y#,]!y#J]!xF4`!xF$S4G!y&D!sb5_!y&9!u/2`!u/4a!u/,^!u/J^!tK4a!{0I!s_+!uX1!zyLi!zy&g!zy9_p+02f!zyah!zy/f!zy,f!zy8_!sD,!zyBe!zy=!'ngP!x</b!x<4!$mp+2`!x<Ja!x<4d!zE&H!x?D!sb5c!zE6!tH;b!sd4e!y^I!s_+!tq2!y\Im!y\&k!y\9cp+02j!y\al!y\/j!y\,j!y\8c!sD,!y\Bi!y\=!'eTQ!wU6d!wU4g!xw&I!wXDe!wX+!sR0g01DgS4!t3-eO1!s\$Of0p+02hp+02nO3!ti$4f>!+cp,!ta%2S4!uU$[O6Q2OQ!s3%gp+02mO3g01EC!sh$!s7$p+02l!s|+e!vt&!$Hg$2df0f2!s>$p+02\!#DP$[O!$xw/2m!#8Y%h!sb,O2S4LQ1|Q1}O1!ww&e!sE1!&2O1Q4!&2M$Q4M!x[$!,Ax$;O1O1S4NO1S4O!#7A&!&8X&2!$`0$Q4!&23&!sG+!th'!$d5%2i!tI&m!tI%P!th2f!sE1!%w81Q4!%w6$Q4QQ!tS6!$bO$Q4!%v_&!#7>J33!|`%31!|`9ip+030!|``32!|`-30!|`+30!|`8i!sD,O2S4R!|c@o!|c<35!#Y,W3!$_k%2k!wT&!$Hn%!wp0h!sB/!wm3!%}m$Q4R!wm7!$Wy$!t1&l!u`/!w~,!st/!t>%!$],%31!v1%!%v$$Q4S!t07m!t0/m!s_/!#cb&!y-I7!y-&5!y-9mp+034!y-a6!y-/4!y-,4!y-8m!sD,O!#6h?33!y'=9!$8DYZ!wv/!tf$S4!%l?$Q4T!wM630!wM-30!u1/!#h1-!sT'1!sT/1!sT&5!sT+!wyJ;!wy&9!wy831p+038!wya:!wy/8!wy,8!wy7!u@+8!wyD7!wy==!wyQ!vq'3!vq/4!tW/!vq$g01F_!uX&3HWF!wW&_!u<'Q!,a\'O2S4U!sq$!,an+kQ1lQ!#;$$VO2S4W!sw$Go!vjC!,QI'ra!#RZ$,2HF!tg$!u{$p+036p+035!u'$p+02kO@Q1^Q3!&Yx%!w=&!,Z0-1!,cJ$4X!,T`'4YO2S4Zp,!&&2$!s^$,1Sg01IDO2S4[!v%%!zC&!t%%4Zg01JQS4\p,1!'Ob%_Q1dQ!s7'g01KWO2S4]!sd-!vM$4XO1S4^Q1hO2S4_!tz09Q!t[%`g01L_S4a!t+3!s7&!sc&b!sZ$!xI%1000!tr2`!uI,!u;%9!sG3Q!u61!t{%!sL%!th2:!th$Q!t`1!tO%:!tO/!}2JA!}2&?!}29!xI$>!}2a@!}2/>!}2,>!}287!sD,!}2B=!}2=C!}2P!v}/;!v}$!wv3;!wv1!sQ%<!wP&!x$6<!x$7=!yj&c!x'8=!x'0!y1,c!t/8=!t/7>!y1=>!t+,!y/JE!y/&C!y/9;p+03B!y/aD!y//B!y/,B!y/8;!sD,!y/BA!y/=G!y/\?!x\=?O2S4d!wV5A!wV=A!wV,g01Ml!#bB<3?!v7$bQ1cp!yp$!,0?04efI!s>$p!#92&!&lo&1DQ2aQ3Rg01O=S4fg01OiS4g!&t4$PRS4h!sM$~O2S4iQ!s?$Q!s:&!#Dd$O2S4j!s9'}O2S4kO3S4lO3S4mg01Q;S4nO2!&n%&O3!&vI,QgS4o!sx$!s+$!&vU$2O2S4pf2g01RES4qQ1DO1O4f1Q!s2+!&ncAg01RcS4r!&o#UjQ3nQ!&vx%7O2S4s!&m`&4t!saA4s!sa$!&rx&O7!&o0IjQ3k!&pG3!x$,uO3S4v!s{'!&o2Ai2<4__x!z\%<!xN&!#Cn&f!sv$wQ1_f1f!#9s%jQ!&sL&!|Y-!{^-9!s+$<f!#Cj&EO1!y|,>O1O1p+034O3!&se4p-0!yt+Q4fQ!yj'SGS4x!s1%T!#cv$gO2S4yQ4jO3Q4kO3Q!yF9!&tKE!xaW4u!w~0g01TYS4z!sX7f3O6S4{!xIPg01U=S4|!xN1!ui$}O3!xFL=4__p!&|2$=!vx&!#CX/f0O2f1!xA,ef1!t4&~!x?6=f0Q4W!#Cz+f;!x01!#V{$!#5/1eO2S50!#;;2?!#;;050!#4x7!sL%!sI,!#5v+4dO2!#;~6@!#5#/=!#5#0O2S51!tX3@!tX21!tX8@!tX/1!#7P7@!t`&!#;IH!'EE%3!'EE83@p+03!'EE`3!'EE-3!'EE+3!'EE73@!sD,O!#;I@!'EE<3L!#;I[B!x#0?!x#3!w|3B!xk7C!sj0@!xk5!#;v8C!xJ/!#<t8C!z+9D!t?0A!t?53!t?8D!t?/3!t?8D!yaN!'@R%3!'@R83Dp+03!'@R`3!'@R-3!'@R+3!'@R73D!sD,!yaB!'@R<3P!ya\F!w\0C!w\3!wY8F!wY-!sl%G!sl0D!sl5!w|6G!tl$!ux%!w#QN!w+$p+03L!vM$g01U`S54Q1{!#R832!-$G;2=O!-$4-55O!-$G256!su7!s/$55O1S57!sW38!tN9!sO59g01Va!u`=O6S5:!v,1Q1h!us,O;!un%WjS5;!v[PO!sk$g01Y3S5<!ss%1g01ZMS5=!s5,[eS5>!s5,]=S5?!s5&O?!z['Dg01^US5@!s@&Q5@!#XB&3!sJ/_oS5A!sJ+A!sJ-!&Q]$f!sB'!#Y&+!$BVO3S!~4&Q!~49Ip+03P!~4aR!~4/P!~4,P!~48I!sD,!~4BO!~4=!,_NP!{f%56Q58Q59Q!yU:P!tB%;Q1^Q!yPR!t}$QQ!yK%PO1Q!yF%!s0$>!s0+?!um'!y<,Q!y7%P!y7:Q!y2%P!y2>P!y28!u9US!u>$!u9&Q!u9+Q!u9+Q!u9+Q!u97Q!u9AQ!u9>Q!u95!{CJW!{C&U!{C9Mp+03T!{CaV!{C/T!{C,T!{C8M!sD,!{CBS!{C=Y!{CQ!xVQ!vN$T!xV&S!xV+S!xV+S!xV+S!xV7T!xVAT!xV>T!xV6!t+2U!t+AU!t+>U!t+3!yZJ[!yZ&Y!yZ9Qp+03X!yZaZ!yZ/X!yZ,X!yZ8Q!sD,!yZBW!yZ=]!#lHP!wI-W!wIAX!wI>X!wI4!sc2Y!sc>Y!sc1!x+J_!x+&]!x+9!sB$\!x+a^!x+/\!x+,\!x+8U!sD,!x+B[!x+=a!x+WA!s{&!w$<\!w$1g01aL!#;_F^!w#$f=!#E$&bQS5B!s_/!sK%!vf'+03]O8!sQ%c\S5C!#~<%!sH%!sD$4!sD%dfS5D!s8%1!s8%f=S5E!sV-p!sV0gFS5F!tt,+03^!x@$g01hMS5G!t4+g01iQS5H!x^%!s?&!#ow/3!w6$!$8B$B!sv%f0O1Q3mQ1AO1S5IO3O1S5J!sK,+03`f1O1Q!sB%!wc%i2>1x!wh$>!wh'O!#<q+!vD4_!vD/^!vD$Q!v?+_!v?'^!$Mw$!v:%^!v:$Q!v5+_!se,!sL%!v01_!uj/!sx$Q!u~1_!u~5!u\2a!u\4!uW5!}UJ!&L\%3!&L\83!|@$!&L\`3!&L\-3!&L\+3!&L\73Z!sD,!}UB!&L\<3!&L\P!xt5a!xt/`!xt2b!xt'a!xt/a!xt2b!se'a!xt8b!x`/b!xt6b!xtDd!xtG!u//c!u/'b!u//b!u/2c!u/'b!u/8c!ts/c!u/6c!u/De!u/D!z{J!&BF%3!&BF8!#5m$!&BF`3!&BF-3!&BF+3!&BF73^!sD,!z{B!&BF<3!&BFP!xL+e!xL'd!xL/e!xL2f!xL'e!xL8f!x8/f!xL6f!xLDh!xLE!tl+f!tl2g!tl'f!tl8g!tX/g!tl6g!tlDi!tlB!z8J!&8G%3!&8G83b!t9$!z8a!&8G-3!&8G+3!&8G73b!sD,!z8B!&8G<3!&8GP!x1%h!x12j!x1'i!x18j!wu/j!x16j!x1Dl!x1C!t]/k!t]'j!t]8k!tI/k!t]6k!t]Dm!t]@!yfI4!&-x%3!&-x83f!t7$!yfa!&-x-3!&-x+3!&-x73f!sD,!yfB!&-x<4!&-xP!wz+m!wz'l!wz8n!wf/n!wz6n!wzC40!wzA!tB5o!t-/o!tB6o!tBD1!tB>!y<J!%~1%4!%~183j!t5$!y<`4!%~1-4!%~1+41!y<8j!sD,!y<A4!%~1<4!%~1P!w_141!wK-42!w_542!w_D4!w_?!sn+3!t&63!t&D5!t&<!xaJ!%uj%4!%uj83n!t3$!xaa!%uj-4!%uj+4!%uj73n!sD,!xaB!%uj<4!%ujP!w3%5!wG66!wGD8!wG=!sl+7!slD9!sl:!x3J!%mk%4!%mk842!t1$!x3a!%mk-4!%mk+4!%mk742!sD,!x3B!%mk<4>!x3V9!w1D<!w1:fV!#dwQ4<!v6$!#dw$4:O!#dw%!s0%>!s0+?!s0&O?!#WN$jYS5K!#:#$4<g01k\S5L!u%'!vg%!$:9&g01ldS5MQ1D!t4&;O1O2g01n6S5N!s=2O7!z0$!t&/oHS5O!t&'lQ1~Q!ss&=!s\+Q!sn&=!sn>20NS5P!sn7>!sn4>!sn1g021TS5Q!ss'!#{4'!vt&1S!v@&;O1O6!sW%2_S5R!sW'!sN$!sJ-!#[O$23hS5S!sG83!sG%5:S5T!x=P!ux$<!sp-<g026GS5U!sT$!w1,!vK,!ue,!s]-5!zc'O!#<gL!$Kg%4!$Kg847p+04!$Kg`4!$Kg-4!$Kg+4!$Kg747!sD,!}wB!$Kg<4!$KgP!z0+>Q!{w;Q!{r/=!z5/!s8,!z}2?Q!{h>>!{h4>!si9!{c=>!{c4!si/!{^'?!{^<>!{^&Q!{Y+?!{8/>!{Y&Q!{T%!sB4!#:J$!{OQ@!uK&!sk+<Q!{J1>!{J+>!{J+>!{J+>!{J4!vK/@!w6??!w64?!w66@!w6??!w64?!w66@!w6<?!w64@!vr/?!w61!sB4!w6WA!uK&!sk+!w63?!w6+?!w6+?!w6+?!w61!#3XI!$R8%4!$R884;p+04!$R8`4!$R8-4!$R8+4!$R874;!sD,!#3XA!$R8<4G!#3XXB!zS?A!zS4A!zS6C!zS?B!zS4B!zS6C!zS<B!zS4C!z7/B!zS1!sB4!zSWD!uK&!sk+!zS3B!zS+B!zS+B!zS+B!zS2!vI/D!vI?C!vI4C!vI6D!vI<C!vI4D!v,/C!vI1!sB4!vIWE!uK&!sk+!vI3C!vI+C!vI+C!vI+C!vI/!}tJI!}t&G!}t9!s~$F!}taH!}t/F!}t,F!}t8?!sD,!}tBE!}t=K!}tYF!yf?E!yf4E!yf6G!yf<F!yf4G!yJ/F!yf1!sB4!yfW!s'$G!sk-!yf3F!yf+F!yf+F!yf+F!yf0!u\/H!u\<G!u\4H!u@/G!u\1!sB4!u\WI!t`%!sk,!u\3G!u\+G!u\+G!u\+G!u\,!|BJM!|B&K!|B9Cp+04J!|BaL!|B/J!|B,J!|B8C!sD,!|BBI!|B=O!|BQ!xy'J!xy<I!xy4K!x]/J!xy1!sB4!xyWL!sp$!sk-!xy3J!xy+J!xy+J!xy+J!xy-!u-/L!tj/K!u-1!sB4!u-WM!sp$!sk-!u-3K!u-+K!u-+K!u-+K!u-'!{#JQ!{#&O!{#9Gp+04N!{#aP!{#/N!{#,N!{#8G!sD,!{#BM!{#=S!{#Q!xK'N!x//M!xK1O!sB/N!xKZP!w1%!sk,!xK3N!xK+N!xK+N!xK+N!xK+!te+P!te/O!teZQ!sp$!sk-!te3O!te+O!te+O!te+O!te%!z0JU!z0&S!z09!x-$R!z0aT!z0/R!z0,R!z08K!sD,!z0BQ!z0=W!z0Q!x&$R!x&/Q!x&ZT!vj%!sk%R!x&6R!x&+R!x&+R!x&+R!x&&!tGU!x3$T!sm&S!tG6!$Hu'4!$Hu'4!$Hu'!sX$!%HrI4Y!yI&W!yI9Op+04V!yIaX!yI/V!yI,V!yI8O!sD,!yIBU!yI=[!yIQ!wdQ!v7$V!w2&U!wd$1^g027QS5V!sG$O1Q1^!sz&!s6+Q5Fg028`S5W!t1@!t#&VO1O8!v]$!si%!{#%G!s3$g029jS5X!s\'O2S5YQ1GO!#j?6Y!#zZ@!yo1W!yo+W!yo+W!yo+W!yoN]!yo&[!yo9!}\$Z!yoa\!yo/Z!yo,Z!yo8S!sD,!yoBY!yo=!-y4M!sJ%f0Q!y'%Y!y'2Z!y''Q!x~IY!x~'[!sd%!x~-ZQ!xl=\!$$HB!t`,[!t`RZ!t`'\!sd%!t`-[!t`>]!#|,>!zL1[!zL+[!zL+[!zL+[!zLNa!zL&_!zL9!s'$^!zLa`!zL/^!zL,^!zL8W!sD,!zLB]!zL=c!zLU!x],]!x]R]!x]'_!u-%!x]-^!x]>`!$%dB!tNK^!tN'`!tS$!tN/_!tN>!$L&<!z'2_!z'+_!z'+_!z'+_!z'N!%lg%4!%lg8!}w%!%lg`4!%lg-4!%lg+4!%lg74[!sD,!z'B!%lg<4g!#5QV!xKK`!xK'b!tT%!xK-b!xK>d!$'4Ec!sf>!$J8:!y12c!y1+c!y1+c!y1+c!y1N!%jw%4!%jw8!|i%!%jw`4!%jw-4!%jw+4!%jw74_!sD,!y1B!%jw<4k!y1W!wc$e!wc>h!wcIf!wc+f!wc+f!wc+fO1O5f0!sZ2g!sZ+g!sZ+g!sZ+!'Dd+!$_-$!#zC,!'<l%eQ1l!$dB,2S5!#=#%!sX0=!sX,!$dn8!#c~,!sM&A!sM2g02:GS5[g02;US5\!tp&hO!v9$!s5$!sW&1S5]!t'/1dQ1bg02<nS5^Q1Dg02=NS5_!sh/O2O1S5`g02>iS5a!sA/S5bO2!sk%Q!sf$Q!sa%!t<'O2S5cO1S5dQ!s_%!s?/e!tW&_Q1`Q!so%_Q5dQ5`!y,'O!#Y=Ln!|A&l!|A9dp+04k!|Aam!|A/k!|A,k!|A8!sD-!|ABj!|A<50!#KhO!zG5j!yF%!z5<k!z5Ik!z59Q5[Q!z'+k!z'%!yt5!y/0!sO'!yj%fQ!ye+!s<$S5gO2Q!y/2g!y/,f!y/0!uH8l!uHIl!uHFl!uHKl!uH,h!uH,!s<$S5i!uH5i!uH,h!{OS52!{O%50!{O9hp+04o!{O`51!{O/o!{O,o!{O8h!sD,!{OBn!{O=4!{O]=!t%'!xeFo!xeFo!xeKo!xe,j!xe,!s<$S5k!xe5k!xe,j!{,>>!xL$!twE!sJ$!twG!sO%!tw%l!tw+!s<%S5m!tw5m!tw,l!z\R6!z\&4!z\9lp+053!z\a5!z\-53!z\+53!z\8l!sD,!z\A52!z\=8!z\]>!t%'!x<C3!x<K3!x<,n!x<,!s<$S5o!x<5o!x<,n!z32!tN/4!tNK4!tN,p!tN,!s<$S5q!tN5q!tN,p!ybP:!yb&8!yb850p+057!yba9!yb/7!yb,7!yb750!sD,!ybB6!yb=<!ybS!wk/6!wkK7!wk,r!wk,!s<$S5s!wk5s!wk,rO!#4F1!t/88!t/,t!t/,!s<$S5u!t/5u!t/,t!xrN>!xr&<!xr94p+05;!xra=!xr/;!xr,;!xr84!sD,!xrB:!xr=@!#3VU!wL8:!wL'!wI,!s9&!wF3!sE'!0[C$!wR'!sx5!sF&!uj&!sf5<!sfB<!sf,!xQJ!-3^%5@!xQ98p+05?!xQaA!xQ/?!xQ,?!xQ88!sD,!xQB>!xQ=!-3sQ!w'1>!w'B?!w'-4!#9d-<!vg$!sb%D!$5b'5B!$M2;f0!$Lz-5!$@R%i2?1z!tm$?frQ5ZfEO6!st,A!$N$=Z!su0!tX$O7!tr1=!t7+!tr0C!$BL1!th,!sW$!$AQ%!tc&o!#Cq+fB!tj/!$C:4!sN'!st0A!tg7>!t6+!tg0!$@#2!tg,!sW$C!tg0l!#=|+f?!tg/!$D84A!tg2!tM,O7g02@!{ID!&#`2!{V&,2HH!zr%!}t&G!sD$!ye$!sN&!0_s&2LO1S5vO2S5wO2S5xO2S5y!sa-!%}4%S5z!s5$dp,1S!xc$2!%U&<N!z[$!s$2S5{O2Q!t4%|O2S5}!t4'j!{`$!yg&!{Z%1d!yx,5Z!s^&O2S5~!ti/!xX+!s[,O!s[660!s[1P!s[3!w]+!#ZM$!#C''2!sj-1!sj0!%Yx+S6!sm$4b!uQ%63O2S64!sS1!%Y_'S65!tB&!s:'!vi&2!0jJ$66O2S67!sq&8O2S69!sq/g02AYS6:!xr$!u8-!s8+Q5eO2S6;!u,+<!sb/B_S6=!sb+S6>!&/r$Q!s;+!{n']!uq0?O2S6@O2S6AO2S6BO2S6CO2S6DO2S6EO2S6!&08%5yQ6F!#8CI!%gf%5!%gf85@p+05!%gf`5!%gf-5!%gf+5!%gf75@!sD,!#8CA!%gf<5!%gfP!vN%1^Q5}Q6E!vWJ!%d\%5!%d\85Dp+05!%d\`5!%d\-5!%d\+5!%d\75D!sD,!vWB!%d\<5!%d\P!vN%1^Q5~Q6D!vWJR!vW&P!vW9!up$O!vWaQ!vW/O!vW,O!vW8H!sD,!vWBN!vW=T!vWQ!vN$1^Q60Q6C!vWJV!vW&T!vW9Lp+05S!vWaU!vW/S!vW,S!vW8L!sD,!vWBR!vW=X!vWP!vN%1^Q61Q6B!vWJZ!vW&X!vW9Pp+05W!vWaY!vW/W!vW,W!vW8P!sD,!vWBV!vW=\!vWQ!vN$1^Q64Q6A!vWJ^!vW&\!vW9Tp+05[!vWa]!vW/[!vW,[!vW8T!sD,!vWBZ!vW=`!vWQ!vN$1^Q69Q6@!vWJb!vW&`!vW9Xp+05_!vWaa!vW/_!vW,_!vW8X!sD,!vWB^!vW=d!vWQ!vN$1^Q6<Q6?!vWJf!vW&d!vW9\p+05c!vWae!vW/c!vW,c!vW8\!sD,!vWBb!vW=h!vWQ<Q6?g02Cd!#K?d!#JY$!sN%O2S6GQ1_!s6'!ud$4O1S6HO2S6I!&`I$B!%%~Q5g!w~%!#Pw$eO!#}@%!s0%>!s0+?!s0&!%gw$!#NL'g!$x{G5fO1O!$x{/!s8%!$lS05g!$m>=!si1=!si>!$c3;!si1>!si3Q!si+!$ZZ9!sT$!$ZZ/5g!sI$!sE-!$S,+!sB5!{S$!$F;P5h!uK&!sk+!$Jy15!$&m'5!$&m'5!$&m'!sX$!%%GU5!%L-%5!%L-85bp+05!%L-`5!%L--5!%L-+5!%L-75b!sD,!}}B!%L-<5!%L-Q!yj'i!{JIh!{J4h!z_6j!{J?i!{J4i!si9!{J=i!{J4i!{J6j!{J<i!{J4j!{-/i!{J1!sB4!{JWk!uK&!sk+!{J3i!{J+i!{J+i!{J+iO!%%G=5k!w6?j!w64j!w66k!w6?j!w64j!w66k!w6<j!w64k!vr/j!w61!sB4!w6Wl!uK&!sk+!w63j!w6+j!w6+j!w6+jO!%%GU6!%Qx%5!%Qx85fp+05!%Qx`5!%Qx-5!%Qx+5!%Qx75f!sD,!#3XA!%Qx<62!#3XXm!zS?l!zS4l!zS6n!zS?m!zS4m!zS6n!zS<m!zS4n!z7/m!zS1!sB4!zSWo!uK&!sk+!zS3m!zS+m!zS+m!zS+mO!%%G;5o!vI?n!vI4n!vI6o!vI<n!vI4o!v,/n!vI1!sB4!vIV60!uK&!sk+!vI3n!vI+n!vI+n!vI+nO!%%GS6!%VX%6!%VX85jp+06!%VX`6!%VX-6!%VX+61!}t8j!sD,!}tA6!%VX<66!}tX61!yf>60!yf3!s8%!yf162!yf;!uG$!yf062!yJ-!sE$!yf,!sB5!yfW3!t`%!sk,!yf2!wI$!yf$!s0%>!s0+!sX+!%%G763!u\<2!u\43!u@/2!u\1!sB4!u\W4!t`%!sk,!u\32!u\+2!u\+2!u\+2O!%%GQ6!%Z9%6!%Z985np+06!%Z9`6!%Z9-6!%Z9+6!%Z975n!sD,!|BB!%Z9<6!%Z9Q!xy'5!xy<4!xy46!x]/5!xy1!sB4!xyW7!w]%!sk,!xy35!xy+5!xy+5!xy+5O!%%G767!tj/6!u-1!sB4!u-W8!sp$!sk-!u-36!u-+6!u-+6!u-+6O!%%GO6!%],%6!%],862p+06!%],`6!%],-6!%],+6!%],762!sD,!{#B!%],<6!%],Q!xK'9!x//8!xK1:!sB/9!xKZ;!w1%!sk,!xK39!xK+9!xK+9!xK+9O!%%G26;!te/:!teZ!tI$;!sk-!te3!%^x'6!%^x'6!%^x'!sX$!%%GK6!+FL%6!+FL866p+06!+FL`6!+FL-6!+FL+6!+FL766!sD,!z0B!+FL<6!+FLP!x&%=!x&/<!x&Z!sc$>!sk&=!x&6=!x&+=!x&+=!x&+=O!%%GY6@!tL$!sm&!%WI56!%WI'6!%WI'6!%WI'!sX$!$exI6!+AA%6!+AA86:p+06!+AA`6!+AA-6!+AA+6!+AA76:!sD,!yIB!+AA<6!+AAP!wdRB!u>%!w2%@!%%G%!${=$6BO!${=/!s6&!$m/K!ul$8!vS$!sd%!zu%G!s3$!$gb<6D!%%'M6!%R9'6!%R9'6!%R9'6B!ySN!+==%6!+==86!t$$!+==`6!+==-6!+==+6!+==76>!sD,!ySB!+==<6!+==M!sJ%f!%%'%6D!xl2E!xlRD!xl'F!sd%!xl-E!xl>G!%%'K6F!t`RE!t`'!tS$F!t`/F!t`>H!%%'K6!%OT'6!%OT'6!%OT'6F!zLN!+:}%6!+:}8!}m%!+:}`6!+:}-6!+:}+6!+:}76B!sD,!zLB!+:}<6N!zLU!x],H!x]RH!x]'J!u-%!x]-I!x]>K!%%'i!vH$!tN$!}?%!tN/J!tN>L!%%'I6!%N$'6!%N$'6!%N$'6J!z'N!+8v%6!+8v8!}w%!+8v`6!+8v-6!+8v+6!+8v76F!sD,!z'B!+8v<6R!#5QV!xKKK!xK'!zY$L!xK/M!xK>O!%%'D6N!sf>P!$|FG6!%L^'6!%L^'6!%L^'6N!y1N!+6h%6!+6h8!|i%!+6h`6!+6h-6!+6h+6!+6h76J!sD,!y1B!+6h<6V!y1W!wc$P!wc>S!wcI!&p^'6!&p^'6!&p^'!uN$5g02E4S6J!vfC!$+b=Q27!':[$g02FCS6Kg02FnS6LQ27Q!+i@%!v}$SO1S6!1V2$S6Ng02GFS6Og02GkS6PQ1DQ6LQ1bQ1jg02HJS6QQ27Q6MQ3!sC%MO2Q29Q1y!s7&!so%RO<!/0`3!'A&%!';@+!/3tD6MO2S6SQ3kQ3y!'9X%!'9V:Q6Nf0!'8I$O4i2@7!/5x%!s9$@O>Q5G!vh%g02HlS6T!t|$Dg02IIS6UQ2rQ27g02IeQ1G!w4%2sp!w91O6S6V!/@/0`O4S6WO4S6XO3g02K2S6Y!sF&6XO3!yA%1^Q1_!#^6'g02KOS6ZQ1<f0O2S6!-1C$Q6[Q67O2O2S6\f4f1f2!'@n$S6]O2i2A2Hx!zV$A!s+$>Q1=Q6\!zB0V!zB1!sQ$!zB$!ycb8!'H6%6KQ6LQ28!yY0mO1S6^!xh&_Q6OQ!yO1Q6QQ28Q6^!yJ'^!yJ+!y?l^O2!y<J_!y<,!y14Q!y+'Q!y#&8Q6VQ!xM%`O3Q!xH,`!xH1!$UE+!x:/;!x:%af6f1Q6]!#3\%!x+/a!x+0X!x+:g02L9!wz3HPO4!'_,%,1SO2g02MD!sK=!$XB,g02NR!sP86>g02O^!sl9!$[^%g02PjS6b!ug&!ud&!s5'!'dd%g02R3!smCS?S6c!sm1c!sm4TG!zwSp,2HFO:!'68'Q!%S4'!$^b12Q1V!$^N/6dO2S6eQ6dO2!sT7!s%'4!$_53S6!$8_$1_!s^1!'5k1!sp21Q1T!sp3!s$1Q6eO2O2p+06S!25K:p+06_!%:T+=!#;'%`!23T&y!24E$6gO2Q1!xf$!#\2&!sU8l!sU&h!sU$!v[,vO2S6iO1S6j!sd=4^!sd&k!sd%!z3+1S6lO3!t@9!vO%!vr$S6m!sg&n!t|&!$@>%!'+:O6c!#@E%a!#@E8Y!tM$!#@E`b!#@E-`!#@E+`!#@E7Y!sD,!#@EA_!#@E<e!#[PO!w1/bQ!xlBcQ!x^$!xI7cQ!x;$!x,4cQ!wj;!sg2d!t&=d!t&:d!t&9!xlJg!xl&e!xl9]!t0$!xlaf!xl/d!xl,d!xl8]!sD,!xlBc!xl=i!xl\f!wG=g!wG:g!wG:!se2h!se:h!se7!x+Jk!x+&i!x+9!vg$h!x+aj!x+/h!x+,h!x+8a!sD,!x+Bg!x+=m!x+\j!w&:k!w&7g02UV!#tU%jp,1Sg02V^S6og02Wh!&yo-6i!vA%1SO6S6pQ29Q1v!s+$!uc$i!'^N$9Q3PQ1?Q!1qe$6PO2S6qO1g02Y0S6rQ6qQ6oQ29!y3$!sQ%1DO1Q6r!sV$p!sA&O<!+'?'6j!$ta'vO2S6s!tB0O5g02YN!uV$!x5+!uB$+03:O5!sm,k!sm'2@O2S6t!sm$X!sR$!sm&Z^p+06l!sm/kp+03;!sm/l!sm+dO2S6uQ2!&V6+!sl$\2!#G_^!+,f'6!#Gg/!s=,O!#Gl'3O1Q!$T+$v!#Gi8!s['!sS'!#N-%!zn'S6wQ26Q6H!#H4&!sr$x!#H-b4uQ3k!#H4&!sy$!#H1Dv!#H12!#J\06Q1|!/Ue$6!07-$Q6HQ4^O2S6{!#J\9!uN$6xQ6zQ4!#Je&4^!yo$!uT`6y!uT,!sv$!uQC{!#J\3@g02]A!#JO%!&ZM'2^H!#PU@|Q6WO4!#K-&6Q!s7&O2g02_\!#4%%!$E/%6!+8y$6}Q1`!sG$`>S6~!~l$DQ!s<%3g02`aS70!s6&2O2Q70!sm&g!sm&!$@/$1`O2Q2_Q!sh+!sK%!%Ii%6o!t:$71!-zh$!#7ZG7!%DP%7!%DP4_Q1=f3!2WR3!#G%-!#GA4o!#F}&S72!#G:4S73!#DR$74!2XR9!sr-!sg95!sg&6n010!s#$20!#[,$!#9JZ7!%F@-7!%F@+7!%F@76l!sD,O2S77!#9M>7!%FC<7!%FCN1!x]0!+<m%7!+:3%`O3S78g02a>S79g02a_S7:g02bgS7;!#6'$72g02cmS7<!xZ$g02e1S7=!sz$aQ1D!#6F$a!zS$i!s9'!$b>%!s=%!%&B'!sC%+06o!s1+70!sK&1Xp+071!sL'!tv&1!s\/m!sv'a!sv/!uP&j!sX,O2S7>Q2e!~]$!/oU-!s$,g02eNS7?!s0$fUS7@g02gXS7AO4S7BO3S7Cg02h\S7Dg02idS7EQ1|!s%f6zO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]!#>$%!u?;!sL%^O1S7_O1S7`O1S7aO1S7bO1S7cO1S7dO1S7eO4S7fQ2aQ7:Q7DQ7EQ!sN%gQ2@!t0,!sS%hO1S7iO4S7j!sX-]Q2d!sP-!sK$kO1S7lO4S7!xV$!zE$jlg02l4S7ng02m:S7oQ7iQ7eO2S7pQ1`!|r+3S7qQ7n!t$&4YO3S7rO2S7s!tD-!sX%!#<>%!tI&!tD$tO1S7uO4S7v!tI+nBS7wQ3eg02oJS7xQ7ug030<S7yQ1`O1O4S7zQ2eQ7:!tN%{O3S7|O3S7}O3S7~O3S80g031DS81!|Y'Q!#A0,!{C$!s0+f7g032NS82!{d11!/s6'a!~t&f0O!+NT$?S83!/o1H!#_1?^Q3b!'y6+!/qAA84!t`+f0!tX%1!s>$5!'|R&73O1O1!#;u$!s+$;S86Q1x!uJ/!%:T$eQ1yQ3~O2O2S87O2S88g032lS8!v@/87!'|~'!s%%Q!#e]%!s%7!'}D0!+'\%7LO2S8:!s:1KO2S8;!s:1HO2S8<!s:1FO2S8=Q4lO3O3S8>O3!'}w%S8?!t=:MO2S8@!s:&8=!sC06zO2S8A!s:029O2S8B!s:18O2S8CQ4kO3S8D!tK%E!tK-F!tK3!t7+!sp+8C!sy16O2S8G!sy$!s$%!sq&H!sq&!uG<IO2S8I!uG92!x#$J!v?$S8K!s}-L!s}'!s/a!uW,!x02JO2S8M!s:1GO2S8N!tx:1O2S8O!s:10O2S8P!xM+Q!v92R!t\'!vB+!w>'!sA,R!sA4H!u1<8<Q!x40S!sY'S!sY4!yW+IQ!z40T!sY'!s/P!t74!uH5!t|6=Q!z9%!tI&U!sP3!w<&NO2S8V!sd4!wN+!zF'!wC+8P!{?&WO3S8X!w;2Y!th'!s/b!v,a!xOG!sA,!{8G!uNe!+2q&!s$~!s$F!#N3+!+:Z,!s+&!#NE$f3!+:j%8O2S8ZO4S8[f9!s:&5O2S8\!+:o$!+;C36O2S8]f4!s5&9O2S8^O4f2!sL07O2S8_f9!+;X+S8`O4O4S8a!+;bC33OS8b!+;bU!+:B$!+;b$!{Y$c!#PR%5{O2S8dO3S8e!+<-,VO2S8f!#<F'!t&E8fQ!+6#%!sg%SO2S8gQ4}O3S8hO3S8iQ3nQ8c!+<R'S8j!+72+!0-/V!+<l$!t=%TO2S8k!+>-&8l!t$f!ty+S8m!suC!+:[9!+:%9;O6S8n!vtH!#Wo'!ys$oO3S8p!wm$!00^$vQ10Q!,Dj$S8q!t~+rO7S8s!u'q<O6S8!+A~A!xR&!tW,uO7S8v!tWq=O6S8w!tWBe!tW2xO7S8y!tWC!|ic4XO2S8z!s:&4sQ4uO3O3S8{!t]$k!|^H!xO%8z!u2+|O7S8}!u2w!tf&!~FI!xK&!tf,~O7S90!tf~c!tfIe!tf191O7S92!xZ~!xZ$1!3AI%2S93!#_v&YO2S94O3S95!x_0S96!xbG9!+E&'7S97!u7w!tf&!vwO!tc08!#6V`!#5&$zQ3^O3Q3k!0=B,99!#7Xf!xr,:!suf!up+S9;!unf!yM&4O2S9<!~x$S9=!wU$h!t6+>!u,dnQ9<!su+?!#6xY!t4F!0G,+9@!sVB^Q3nQ!+T;+9A!+NC,!tO:!szG!yU0BO7S9CO8!s$%S9D!s1'!s$5!#U|@!s+$<i2B4__x!#WR$Bi2C4__x4!s4$Ci2D4__x5!s4$Di2E4__x6!s4$Ei2F4__x!%kN$Fi2G4__x!t$%Gi2H4__x!t0%H!s+$=i2I4__p!#cy$Ii2J4__p!tD%J!#V3G!$2Q&f6!#CP$9Ef8O!%ei%f8Q1ef4!+PZ$9FO2f6O2O2S9G!$4?$f8O2S9HQ9HQ1^f<!s[&:!#?R$9I!%g$$9JO2S9KQ1^f>!sH&<Q1ef8!s}&L!%e{+9MQ1^f@!sL&;!t_&N!sn&OO2S9P!u#,;!tp&!#rl'9QO2S9Rf=!u6+=!tY&Sf!$9N$9T!se,<Q1df9!se/UO2S9Vf?O2S9W!sL&?Q1ef;!ty&XO2f<!so%Y!so,=!uk%!so-ZO2S9[f>!tV+>!uA&\f=!se%]!se,!+kt$S9^f@!sV+@!u-&_f:!sV%`!um/!sV%a!sV0!t-%b!u^'c!wg$df@f;O!0KE%9d!w{&AO2S9e!s3&>O2S9f!sm&A!u;/gQ1efB!up&hO2S9iQ1iQ1^Q2FQ1_f@fBO2S9jO2Q2B!#kT'!s+~!s+$!+]+'!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$=!s+$I!s+$Jf0Q5zQ62Q65!#jn+!$|P+1S!#km$!+ul,X!#`j%Q!+Ji&6!&@e$9kp+071!#a3+f6fKfLp+01Ep!0EC&Yp+03Xp+03!s0$]p!'nB&fp+03kp+03lp+06[p+06`p!$'x&bOM!#b#-O3O6O8Q2QQ1E!+&C$9lQ9l!#pK&?Q9lO1S9mg0343S9n!#eL%3Q1RQ1dg0353S9oQ!#o0$5Q!#o'`!#nx&!ut%!#o'-2!#o'12!#o'-nQ!#o'=k!sX,O2S9p!#o'@Q7?O3Q7@Q7AO4S9qQ7]O2S9rQ1vO!tB$9O4Q1]Q9lf0O2S9sO!3`x'367S9tf0O1Q9oQ9qQ7eO2O3O2i2K2bspB012KO2S9ueQ!#rg+Q7BQ7fO4S9veQ79Q7:Q7CQ7jQ7~Q!#iZ,1d!#rB%!-/t'6m!s''5UQ82!#r-'1!#gq%!v7$!#iN+!#iK%84Q85f0!ss$!#gx0!/v;$6mQ87O2Q89!s3'!0Z7^9C!#<?'9C!0XCG!%Xl%!v{%wQ1jf!-UR$S9x!$5K$4!s;$!$Em&!}w/!uL&p+04_O2!{J9!{B/9mQ!{53!x#'gO2!w0$!x_'!xU,Q!xP1i!xP%!xJ'!xG4jO4eS9y!xG-mQ7}!xG/!$/O0!s/+f5!xB%!'^y,!#ns&!sI+!#nr+9z!xM1!$0G+!#mK09{Q1x!sy,87O2S9|Q8!tO-!#m10Q1!#m-K8AQ8X!#bN&9}!sE&!s/]!#_~8!#^f78[f9!s1'_f5!#]X,9~!#^R3!#_5&4Q8^O4S:0f2Q8]O4O4S:1!+l{Y!#Y'IfQ8oO3S:2!#U[0:3O7S:4!#G:Y!#EiC!+re&!#^E/mO2S:5!#^E$:6O3S:7!tc28O7S:9!tcZ!#Z/B!#\4'8dO3S::!tJ2;O7S:<!#S0~!u{$rO2S:=Q9=O3S:>Q!#XYL!u#%:=!u#+?O7S:@!#Rx}!#XYH!yp%!#Rx-:A!tcZ!#UpB!uy%!t90B!#T3fg!#Q8$:C!w$$6!w$+D!#Q8e8g!su+E!{?Z!+}HH!#RI'O7S:F!#;J/O8O8S:G!#O_R!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#O#%!s+$I!#7kD1^f9!#NT'66O2S:H!#MN&:I!#<_&!sF$1Q1ef6!#I0$:JO2S:K!#MY$:!0lb$!#Nh'9!#JU$:M!sE&N!+j[,f9Q1df6!#J0,:OO2f:!#K:':!sc&Pf9O2S:Q!sb/5!#Kj$:Rf<!sV+<!u+&Sf!%;o$!#Q/,!sS%Tf<O2S:U!sV+!t-%V!#Q'$Q1_Q9ZQ9X!sw&`f;O2S:W!#?p+:O2S:XQ1_f:!#Lu%:Y!sD,!ts$ZQ1jf9!#?y2!#KJ~!#KJ5!#KD%5!#K8I9k!#J|+!#H=$!#>A&!#K+5!#Jz0!#Jk/D!#BGYrQ2d!#B?El!#B?0S:[!#BB3mO4S:\!#Gc-sQ7|!#Au%!#G^$m!$:#/:]Q!#WH,!sI&n!#JE-!z],Q6!&Sa%!$Kc%!yj%^!,-j$!#B\%:_!,4j/1!#AcFBQ8W!#Ac&:`!sE&!s/>!$,iF8J!#~I,iO3S:a!#Am'!t7%b!tV6!$#\%iQ4jO3S:cO3S:d!sV&e!tU'!s/Pb!uEE!s/Qe!s/j!t^j!v\,!$&l'A!w[4G!$&~+!wM,!wO+f!sz'!s/>!uH~!uH3!wy,!t:>!ty>!x`J!#II0S:g!#IR0!s$~!s$2!$&L=8_f9Q8ZO4f2Q!$&0/:0f3!#JG%!#JDB!#Eo\93!#G8%h!#C|M!$$w88O2S:i!#IX%!~9$k!#C83l!#H1}^Q:CO3S:mQ!#yYR!#l1+:nO7S:o!ttw!tf&!#G~Ik!tf0O7S:p!tc}!wi+!sSBh!tc4q!x>}9<Q94O3S:r!x>T!#G4/s!vVxr!vVT!tc0t!#L$e:5!#L$%uQ3nQ:j!tZ+!#K}c:5!{v+!$-1Z!t4F!#3=%2!#Hf'!#ts':x!voBwQ!#Ms-!uj-!#3E]!#3K'wO3S:y!vz&!1;P$!#6%&!1Di%dO2S:{O!xlI!#SV$:!$di&O7!#NQ&|!#NQ|Q!#DG=!#Kv'2Q5{O2!#u|/:JO2f2!#LE01!#Lw$!#MV,}!s\,:!1kQ$!sU-2Q!#Mv&S:~!#My'9L!t#53Q1df7!t#-;0O2S;1f5!t`+5!tq%3!s_17!#G;$;2f;O2S;3!s=&;!#NW$;4f7!sV18!sV&5f7!t$+7!#NT$;6f!,cn+df;!t\/7Q1ef<!#Q5$;!vD'`f<O2S;9Q1^Q:ZQ1_f9!#vI$!#IU-f9!uv$;!#vK,!t+%2d!#Oi'aQ;:!#N|~!#N|6!#e~,!&c:,!#Nj7p+071!$qb$!#Ns,6of6!#rc>!#Ng/B!#Ng-Q1dQ:]Q1`O2S;;g0374S;<Q:]O1S;=O6!v],9oQ7BQ7pO2S;>!v_0!sA']O2S;?!vk-1dQ;!,\c%1dQ;>!$i|%O2S;@!#N|3sO4S;A!#N|-vQ7{!#N|%!#Nh$!#P]=4Q1Rf1O!&<j'!#PY777!#PQ-!#Ns$!#kI-:]!$\p+>Q7>p+042!tP&7>!}^$!su%p!#p]:Q77!#p[3!sa$!$YK,1b!ts+1S;B!v-%CO2Q89Q7>Q;C!#pw^!$-,`!$83$O!$q''S;D!$/1k!$CV'@!,VX+7!#riI!#r_&4OO2S;EO!#r_0!vz%yO2S;FO!#rj3Q77p+040!#rh7;;Q!{L$!#rpLpO!$qe$!z%B!sT&u!#ruAvO4eS;G!{[-!$c='!'#x'!|l&uO2!s1'!$ck%2O3S;H!sz4zO4eg037U!sy%O2S;IO6!s$,g0386S;J!s[/!$e^%fQ80O3O4S;KeQ;Kg039=S;L!sB$!t3'3Q9qO3S;M!s['z!s/'!$ev%Q!$fV+!$gS%Q!$h-+f!$el+!s$'S;NO3S;Of0O4Q!te+3Q9qQ;OO4S;PeQ;Pg03:KS;Q!v3$!%&O%76Q6gO2S;R!%5^<76Q6hO2S;SQ6jO3S;T!sG6kO2S;UQ6lO3S;V!sG6nO2S;W!%'`1S;X!sQ52bO2S;Y!$s-%1!sN%Z!sN6\O2S;[!$sV-S;\!sN6cO2S;]!zC$!#8V&!sS%^Q3QO2S;_O2S;`O2S;aO2S;!tN$cO2fCQ;QQ;TQ;cf?!s1$VQ;bf;!s1$XQ;af:!s1$ZQ;`p+06i!s4$\Q;_p+06h!s4$^Q3Qp!$zL$PO4!s$/!tw,!wC$Q!$+$'6!$+$b!s1-2Q!$+$-3!$+$13!$tc5!$+$277!$'lN;dQ7]O2!y\1;S!uV&;dQ7EQ7^O1S;e!sL4U!sL1`O1S;f!sL4W!sL1_O1S;g!sL4Y!sL-!sD5[!sj1bO1S;h!sL4]!sL1cO1S;i!sL&3Q!#<u$!s$'S;jeQ;jeg03:fQ;d!z8&a!%3&$g03;nS;!|2$l!%S0%;kQ1yQ7]O4Q2aQ!s=0lQ;e!s=54^Q;f!s=56mQ;g!sk6OQ7!s=7UQ;h!s=6WQ;iO4Q2eQ;l!xX3S;mO3S;neS;oQ;nQ;QQ1^Q5zQ1!+y6$1!%J2<!s%~!s%=6f!%%T4!s$/S;p!sGA!s$CS;qO1S;rO1S;sO2S;tO2S;u!yQ$!'&'&6iO2S;vQ1jQ6iQ!sM%wO2S;x!sM&6G!v^$!~%&6MO2S;yO2S;z!sG'5Q1!&VE+!si&{O2S;|!t8/!#5R$2S;}!-wm$7!#k8$!%+_-!4^?=!s%~!s%02M!vuE!s$SS;~!s94<0O2S<1O2S<2!vD33O2S<3!vD&3Q1MQ;pO1S<4O2S<5O2S<6!x10!#62$4O!st$7Q1j!s8,!sc$qO1S<8O2S<9O2S<:!sc1a!sc-;!sc$a!sc-!vC8!uF7<O2S<=O2S<>!uF3!ua$?!uF&0!}=&;r!s^%@O2S<AO2S<B!yf'!-=G$a!yf/<CO2S<D!u00!$=A$m!u81EO2S<FQ1jQ<E!#Dr$<GO2S<H!#<0$<IO2S<JO2S<KO2S<LO2S<MO2S<NO2S<!sV$PO2S<!sS$RQ;QQ5zQ;t!,yA0!#Hym4{O7S<S!#~m+@!#W/G=S<T!,v}+9wf!us$UQ4w!#QS3=S<Vf0Q5|!#xj%1\O!,{l=!uQk4{!#[8G^!#iq$<WQ!$2'/<XO7S<Y!#^7+!#L?J!yC%Z!sn+[!vlI!vi+f1!#W,%0Q!';e+<\O2S<]!#KI$!t0%^!w,5f0Q5z!w&:O4S<_Q;QQ;xQ<Q!s/$vQ;w!wAy!vKA!$kH$dO2!#go/Q!-#4Png03=6!wC'!-#1$vO2S<`O3S<!1xa&!wBRQ1_Q6d!-##+!~C$5Xf1!t&&bO!-##85x!%_/&1`!{A~!{AM^!{30!vvK<aQ3kQ!zz+!zwWf0!$1=%Q1jQ<b!zj$!vQ8!w0$!vT$O2!v[;O4S<c!zi$zQ<PQ;QQ6GQ;y!#WX%<TQ<Vf0Q6I!%MY'!2R@$!wF~!wFP!%LW'!{>L^Q3kQ6S!wFa6H!wF&f1Q6M!wE:6G!vS>O4S<d!w>$|Q<O!w>$5Q;{!w>38!$1j++01H!#7z~!#7zToO3!{j;!#79^66!$`/'Q!#7%9!$4z-!v65O4S<eQ;QQ<2Q<N!w'$}Q<1!#_l^3l!#=RM!v>$q!#=<1f0p+074p+06^O!2-^lx!#<+T<0!#aE'!u@H|!{N%<0!$S[5!uG%Z!#_q14S<f!wF$6Q<M!s/$3Q<5!{B2!#DW$5Q1qO2!s0$!#iC$!#3a~!#3aM!#cf-0!%RL$3!#3qW!w:&4!w:L!|#6jf0!/6g'!wQ$4!#8@<!#H[$5!vr=O4S<g!w[$:Q<L!s/$7Q<9!sP$!w601!$:OH4x!s+$yQ8OO3!$:Z,<h!sP&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!%<#~!%<#U!%:DCQ!%7~D!$%f\8z!$W,$<i!$0m08|O7S<!tGx!t9&!$5X'8~O7S<k!t9~!%'e'91O7S<!$9tC!%,BD!%+#D!$`@Y8g!#8l39!#8l,S<m!$29a4v!v1$!%&A&!srC!$VD,!#:,L8!#:,,O8S<nO8!$Vv~!#:p-!s%:9G!$TO-1df4!$#y+!$/,/!$TK$!$,z,:}!$/,%<o!s:&:!$0-$!$,t3:OO2S<pf9!ss&M!$,j%!sI%:R!$zZ$_Q;4!$V1/:Tf;O2S<qQ1_Q9N!$Uu&^f?Q1jf:Q4V!s7%_Q;0Q9XO2S<rQ:Y!$UQ$<8!$UO~!$UO:f0Q4U!$ya;72!$,c-!$yW&!+5W$<s!#_Q%6!$UT$4!#bE%6O1f9p+03[p+03\p+03`p+03ep+03ip+03mp+06!sp$eOC!#?X0Q;QQ<>Q<K!s/$;Q<=!#D;2_!tD,Q<sO2!tS06e!#@Q0S<!#`9+!%\WV!%\8'!%W7'!$Nn/!%V\$<uO!$NT'<v!si4:!$OG<!$S|-kO3S<w!sw%x!sw-y!sw4A!se7!$P7&!sn%z!#:7%!si%{!#;x&!tk5<!s{4G!%[9$<|!sg-!$pb&!s/b!vu6!%\l3!tW,PQ4mO3S<~!v2$=0!t^,=1!t$'!uP+!vD'!sA+!sJ,y!sS3!tU6NQ!w:/=2!sk'2!sY4!%[8,!xf/=3!sY'!s/P!t74!uH5!t|6AQ!y?%!tI$!sM4@!sV4!vz+!$Z{-!s/$4i!yG%=4!#@\,!uG%5!ti'!s/b!uta!x>G!sA,!zBF!uNf!#EK~!#EK~!#EK>!$TtD!%U>C!%S[D!%RLD!%Q=E!%OSC!%N5D!%LoD!#Ddf!%I,D!%HXD!%H'D!%G=D!%Fh[!%Vb9>O6S=6Q!%F%/!#D~L<!$>`+=7!#Dz0!s$7!$u-}B012Ji2L4__p!%F=$L!#>dJ9GQ!%DJ$9KQ9MQ9PQ9TQ9YQ9]Q9`Q9cQ9dQ9eQ9fQ!%?@&fLQ9!3uZ%A!u{$!#Cp[!s+S!#DH[!s+$!%?=%!s+$L!+:e'!#BQ'O2S=8!%?XD!#Du0X!#CE+!#Df%!su'f9fNfOp+!2fV%Lp+!1Y/$!#Dy<np+03op+06^!#E''d!#D7$N!#E05BQ<J!s/$?Q<A!#bE7!%E%$!s0$p+04!#bE~!#bE-9B!|\X@!#ac]!%:l$jf1!sm$!yF4=f0Q;}!v#;O4S=9!vh$DQ<IQ;QQ62Q<C!#nT23!$x`/L!#Hk1=:!#Hk`<Q8XO3S=;!#@A%<!#=;&!s/~!s/~!s/~!s/~!s/~!s/~!s/2!#CY~!#CYU!%>CD!$iXW:!$'j0!sSA7!#a{/O7S==!#?-B!%>~[8tQ:8O7S=>!sg[wQ:;O7S=!#@zC!vWX>Q!%;FR!%=-+=@O7S=A!tf}!x?P!tf-BO7S=C!xBD!%?8C!%=uD!%=+D!$4%V!/4O$!$o?+=DQ=6!#d4E!%=\C!%=/D!#dx,<[!#F#$S=E!#F>~!#F>:!#F6P!#c+$;6f0!$e<&f0Q1ef5!$j1$=F!#d:&S=GQ1^f:!sK&9!$kN$=!%=,&!%<X-2Q1ef7!sg&I!$;&&=J!sL%>Q1_Q:P!s^'!#e9':Q;0!%bQ$S=K!sJ$Sf:O2S=L!sL+9R!$mM/1ef:!t4$O2S=M!%;M$!sP'V!%dG/5{O2S=N!t'%O!sL+;5f?!sL+?!uH&P!#fW/!ua$4YO2S=Qf?O2S=R!sV+!s|%Sf!/Q4'1!/9[+>O2!5xU$!sR$!$iY,S=TQ1ef?!u/+!%>A$`!t'%V!$ES'f>O2S=WQ1_f>!sB%!53N%=!$6s0!#J3~!#J3\4W!#Iy,!#IpI!#gb2!%VP'9!#IuNm!#Ik2J!#Ik5HQ3Q!s/$FQ<G!#Ik3!$In%o!#LC0Y!$Ic$=ZQ=Yp+043!#I~~!#I~,!$jT/;D!#ILT!$iY$jf1!u7$!#IL7!#O&$=YO2!uS9O4Q1PO4S=[!$`G0!$`M,!zu&g03=YS=\!$`O%7!$`Ob2!s1,3Q!$`O-4!$`O14!%f/5!$`O2<E!$`ON=]Q7\O2S=!20+$Q=^!}0$O!$ST/Q=\Q=]Q7^O2S=!2$}$Q=_!sO>_O2S=!1t]$Q=`Q6M!sO;`O2S=!1ux$Q=a!sx>aO2S=!1x9$Q=b!$6a$!sO8bO2S=!1q^$Q=c!$2v$!sO8cO2S=!1ej$Q=d!#x@$!sO8dO2S=!1g,$Q=e!#Zi$!sO8hO2S=!1iF$Q=f!#Q\$!sO8kO2S=!1cA$Q=g!ul>tO2S=!/vq%=h!/kA&!$bk2!s$'S=ieQ=ieg03>]Q=]Q!$bn$6PQ1DO2S=jQ2s!&g~%7\Q;sO4S=kQ2aQ!s@0^!s@&l!s@4_Q6MO4S=m!s@4`!sZ&n!s@4aQ<0O4S=o!s@4bQ<4O4S=p!s@4cQ<8O4S=q!s@4dQ<<O4S=r!s@4hQ<@O4S=s!s@4k!tj&t!s@4tQ4OO4S=uQ2eQ=jO1S=v!|B9S=wO2S=xeQ=x!#5Z$eQ3Qeg03?f!~c&8!~cc3!s1,4Q!~c/5!~c25!$lj5!~c3!#8'$n!sX,O2!~tNQ=vO2S=yeS=zQ=yQ;Qg03@oS={!$sq%7!uk&9!ukc4!s1,5!uk06!uk26!#6-5!uk3=Y!#5PO|Q2sg03B7S=}Q2_Q7rQ2gO4S=~O4S>0Q1^Q!ug-!sU$Q!sP&nQ!&`l$!$_j$!/B|$S>1O3S>2!sk%>3O4S>4!sk?q!sP&5O4S>6!t=BoQ7lQ;iO2S>7Q!&`x/>8!sn&9O4S>:!snB]Q1v!&aG$>;Q3eO4S><O4S>=!s^D2@Q!uX%>!s^&?O4S>@!s^>>8!sP&AO4S>B!$aq$>CO2S>DO2S>EO2S>FO2S>GO2S>HQ;Q!#5U%!%UP&:!2C0$S>I!#?`a!$aQ,!#bD@!%<~$!%;H'{!/Z2K!#?y/<!#Fn%Q!3SX$dO2!$Yk:!$b,'^O3S>J!#BKm!$a-K!uc'94!$P}$!&5Y+>K!ulQ]!ul$df1!%40%!x%$L!uo9z!uo0M!#Bg2!#;O&!%+u$=|!%5B$>N!%5B0>N!t8/OO2eg03C=S>P!sY$rO2eQ2_p-0Q6Y!zS&=~O3g03DBS>Q!zt/6T!sG-S>RO4Q!sl%>RO2!&ux,101eQ>0eS>SQ;QQ>4Q>G!zw,1d!#5+%@!tt,!s8%>1!tv&!#HX%3pQ!3YG%76p!'<8$!xk5Q!$Qj~!xh,!#jt$>1O2S>T!xs4U!$Q{J!xj&!u`+S>V!xj/!uc-\!$R-2!x_7gO2S>W!vi0Q>W!t,,O2e!wi'2!xW6>3O3Q!xR:>3O3S>X!xR,X!xR64eS>Y!xR$6Q>F!%c[-72!#ML/>Z!s@$!%63$_!%c^'73!sL&!1>P%!%=V+!%h{%012?S>[!yT,>ZO2S>\!ub'Z!sZ2S>]!y,,1!#m@F!$6s,!$-i$!#mH$>^!sP&!s/>!%c|5!$7/6:c!#<J$S>_!$0g:!$6&'=!tS1!%]5&!s/5!sb,J!sY$!sW&a!sN'!s/>!uPA!#ifH!|y+!&$w1!%]+1!&_b$4O2S>bf8!%]Z+6!&%;+O!%]HF!$,Zf!%[r^9=O3S>c!$Lk0:nO7S>d!tGw!t9&!&P?N!%Y`->e!v+}4s!%Y`$>f!v+0S>g!ttBpQ!&KV-O7S>h!vYxf!vYT!tc0i!tcC3!&clf!&NV+>j!#he~!#he&!#\E9!%Y2H!%\{,!#DQN!%Wl'S>k!#ik&S>l!#i|xQ!#8>:!&I$$7O2S>mQ>m!#fM+2!$Ns$!$NF%=H!%Vp4:OO2S>n!$Ni,!%VZ'!$NF$;4!$Op+!%VX$9N!$OX%!tE%!'BU&!%|x$>!$P&&<!#g,,>pQ1ef=!#jD$>qO2S>r!#;2$f=O2S>sQ1^Q:WQ1_f;!&Lw$!#>D'f;f<O2S>tO2S>u!#f|~!#f|8f0!#fR/!#fM38!$O@,7!%13$>vp+07!+:A%7!1Pf$74fPfQp!%Uv/gp!&I[%41p!%V$&ep+06fp+06g!$OB0!#>0/!#D:2!#:?%p!0/3-S>w!#DOC!{}@y!&XV/!{{I:!3u~1>x!{dI!{--df0f!#GJ+!#A}%f1f2!#Ar3!x?5!'0;'!w;'!%Q6$!$0E0>yO4!#B6&`O2S>zQ;<Q>ZO1S>{!+La$!#EY2pO2S>|!'D9&!#Bu%|!#CQ3S>}!#Ea&7!{K$~!#Ed45!#Ed=5O3S?0!#Ed'?0!#Ed2S?1eQ>6eQ;QQ>:Q>E!#Ed'!&E;,X!#Eh+?!sD%!#Eh/!sP37!sP%3!uD5?!$=m$?S?5!#Er+?!s@$6!su&?!wZ3S?7!$oBD!#E04!$o4+?8!sE4!$UO?!#EO&!sf+9!sf&!so+!s/l!t$J!#E3]!&F]03Q8_!&}z,8]!&G>/?:!&G>>ZO4f8!#EW-!~j`!&iz%!$+0&S?!$G~C!#FLD!%<s=!$G_8:O!$$mE!#Cz\:=!%{t$?<Q!$-l/=@O7S?=!tGw!t9&!#H;+?O7S?>!#D`}!$1:N!#D`-?!$2wZ!#GXB!$6S$!t90@!#EQe!$1^+?!$0mC!#EsEx!{3[?!t{A9!xo%!%w]+S?!$2J+!#E#&S?CO!$/}~!$mG?!#D~$!#;Y&f2O2S?Df:!$l]0;0!&D-+9I!$,%49QO2S?E!sI$!&D=,;!$/#$?FQ!$/#$!$m]-;5!&DO&:V!%t?&j!%ss&?!&m|&:O2S?HQ:XQ1^Q>sQ1_f=f!+>\$!#DZ~!#DZ:!s+$=!$I/%!$+714Q>v!#@'06!#Dp,!$+,'!#DS$1N!#DXD!#DS%!&CC/S?I!$J11!xG<!#<u'!&8?@!&8/+!#X\<!&Z@/:0f9!&Z'&?J!#9lB!$A%D!$@bD!$@CD!#6QD!#56D!#4Eb!#9Z$wQ4u!#e/$!&Rv+?K!tJD!~s-x!~q%L!~m|!$;l6!ydG:IQ1^f;Q!&PY&=Q!&PD2;0O2S?M!~e0!&O;$:S!#Pr+!~m&V!~m&!$x0%!#I~&8!#Q_$!#I~8!~5~!&s3C!~M4!#P7+!~WGp!47r&Np!3+X%!~X2!#P$$!~N4N!#L:$?!%uq$S?OQ;<Q?2O1S?P!#L:7>7O2S?Q!sU&R!#L='?Q!#Iw5S!#jx'8O2S?T!#L=49!#L==9O3S?U!#L=+U!#L=4VeQ>:!#L=$=Q>DQ!%gJ$!u%%6sO2Q>IO2S?!&Tz'v!$?E$?XQ!4P#%3EFS?Y!tN+1RQ6sO1S?Z!&QK$3eO3S?[O2S?\!#pY^!#F'<<XO7S?]!}W+!%U\W!#yd0<`O3S?!&Ax'?_Q>K!%}GN<\O2S?`!xk/!%Td&?aO2S?bQ>L!%DR3!#w,'2S?c!y{1dQ;QQ?XQ?[!vb&!#V~3!'s,N<`Q3nQ94!#Ea'!uL9Q?X!'r}&!s+$@S?eg03FFS?f!x^+!'a-%!#~Rj?_!#}uR?b!#3Z3=Q!#}V0S?g!#}Y~!#}Y3?^Q3yO3S?h!#Z&/!#}YWQ?!648%!#Yf7=Q!#}G0S?i!y7&6Kg03GUS?j!&1N'!+E{$!0xz,yO2S?k!'zB+?jQ1bQ1_g03GoS?l!s`+!sX'6w!+F#k!0`+%!'|lC?k!'zA2S?mQ1!+E@'s!+E9-1dQ6sQ3~O2S?n!#6?$op+034f1g03HQS?p!s^-ZQ1<f1O2S?qO2S?rQ1jQ?qQ?nO2S?sO2Q1^Q!s<+!t%%1yO!$=7$?tg03I8S?uQ?rQ?s!sO4Df0!x>$>Q1yO1S?!~Z$wO2g03IaS?xQ?rO1Q6O!#=U&j!sY0j!s=&?xQ1j!0fT%1i2M1y!sH$!7Kg$>S?y!u#$q!+#%%!u>%zQ?nQ?wg03J?S?{Q!#>j5d!t;0!s19d!sS&!t%$g03Je!s7%g03KH!#aG$0O2O4O2i2N1m!s]$Ni2O1n!s1$OS?|!w+$s!+'G&sO2S?}Q3~Q?vg03KlS?~!z7&!s%&b!s%$!t]86P!++O&bf0O!'xV&>S@0!zP-S@1OBO<O6f0O4S@2Q!wl$LQS@3!-,u17!7d~%S@4O1S@5!#7M&bQ@!%pF$@6Q@3Q5cO1S@7!sD&5dO2S@8Q@3!#h;%!->O$@9!sd,!s>-O2S@:g03M6S@;Q1lQ5vO2S@<!#MO$!4]~$@=!t%'v!#Mu&Q5!#B-1S@>!t-'!sY$?Q3Qg03M^S@@!s}%!1Og$0000i2P2Ha!v9$PS@AQ!sS$!t1'!#3F0PS@BQ!tg%1!tg$CQ!t\+1!t\,!#Cd2S@D!s|&!tL%1!tL-!tF'E!tF01!tF4F!tF&2!vn$G!tF,2d!tF+4V!tF3H!tF02d!tF5I!tF0!sh0!sF$J!uf'pO2S@K!uf-p!uf,q!tF3L!uf1p!tF5M!uf1q!tF3Ng03NBp+07B!#6r$@O!sR%!s9$O!#px'y!s1,xp+07!+\+$!t^3!|?'!#6|2!#n'D!#AOV?^Q3nQ!&Q}'!#\9AwQ3kQ?h!#YC+@Q!#Bu`!tL1S@R!tOG<W!tO-S!#oeP!#C7$df0!{|&T!#op$jf1Q1dQ@T!#8P+@U!sT%!#p#&jf2!#Cm$5{!sH'V!#=F3<f0!#9n%?O2S@Wp,1Sf=O3S@X!#;'$i2Q7__sat65!s7$Qi2R!s7&!u2%Ri2S!s7&!u=%Si2T!s7&8!s7$Ti2U!s7&9!s7$Ui2V!s7%7!#<9$Vi2W!s7&!&H?$Wi2X!s7&!$7u$Xi2Y!s7&!#qq$Yi2Z5cstr!sW%Zi2[!s5$!sw%[i2\4cstr!s4$\i2]3Hx!sA%!+[,1O8!$Yy2Q!$><$!w5%YO2Q>O!#<i%!#K%%Q!#J|0@YO1g03O3S@ZQ5XQ4Y!'>U%!#K3%!wA%[e!#M'1>;O4S@\!#MV4<!#MV=<O3S@]!#MV'@]!#MV3@^eQ>=!#MV$@Q>C!#MV0t!#OC&p,1S!$;6-S@_!sM&!$H[$2S@`!ud86tO1S@a!#Mb,@bO2S@c!#Mb^!#MCEoQ>U!#L`H!#LU$3sQ>!#6o09Q!#L31@dQ;QQ@`Q@b!#L3f3`Q3nQ>T!#DoB@`!#L31@eQ!#L--t!#L-o!4w[D!s+$!#L-,!4wB0!#L-8@f!#L-m{!#KNR!4u30!#K>8@gQ!#He/t!#He2t!#He$@h!{e%i!#He%Q!#H`+t!#F>$@j!#Go%@hO2S@k!~k%!s<+!sr%!#7++lQ?uQ@jQ@k!sJ3?vO2S@mO2Q?xQ@j!#H<?!#Go'?zQ@hQ@mQ!#G_^?|!uw$t!#Fx&tO2S@n!#Fx$Q!#Ez0oQ@lQ@5Q@6Q@7Q@8Q@9Q@:Q@<Q@>Q@AQ@BQ@CQ@DQ@EQ@FQ@GQ@HQ@IQ@JQ@KQ@LQ@MQ@NQ@OQ!#>W~!#>W53a!#>WS3z!#=-,!&rY+!#=9W3h!#=//3h!y%-qQ!#<h6Q!#<Q&!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$!s\%Y!s+$Z!s+$[!s+$\!s+$!#:}J2@O2S@rO!$RN,!#8],!{H$!#8O8@rO1Q!#;0$>!5'Y$!#;01s!#;03>O4S@t!#;04?!#;0=?O3S@u!#;0+u!#;04veQ>@!#;0$BQ3Q!$-w%!$-_'?!$Oa-!$9-'@w!uL38Q1Rf0!uK+!#W3'`O2O1S@x!uS-!vr$?S@y!#<D%?6Q?7O2S@z!vO$w!vO8?!&\M0!#;z${O2S@|!#qP-!~<7!s%'!#q2$!$-}+IQ<zO3S@}!$-_$@~!sH4M!$/f,A0!sE4NQ!$Mk'SA!%T[&!sm+!s/+!s`+!s/+!sJ~!sJj!%[_-=0!u[+!$PK&!s/+!t+61!sJF2!sJi!%]U5!+;S3!$4K-!%_Z$!#vu%!$Rj,!w;~!w;5!y?~!y?&!v5,!+:C,8W!ul+SA!%]A&!s/+!t76!sJ~!sJ~!sJ~!sJ~!sJ~!sJi!$<&H!s$~!s$~!s$M!#B['!$&_D!%E+D!$=Bf!$'mD!'\UD!'[SD!$<S~!%Cl+=BO7SA!uGD!$,J~!$,J+!$:<f!$,VD!$:^D!$,x,!#IE9>kQ>x!'0y&O8SA5!$:32!$-L~!$-L%!#BZC=GQ>oQ>o!%B@';4!'XY&A!$&++f4O2SA!#k_$df4Q1ef9!$WB$A8!&FQ+!&#^$_Q:V!%Br$A9!$/5-<Q9ZO2SA:!'}c/66O2SA;!'/#1f=Q;7O2SA<!'0>/;8O2!$X<%!sP+>Q>pO2SA=!%BK&=S!$:o%!%C2%afAO2SA!+%g&A!tA&?!%CX/!tn$4YO2SA@fA!tA+A!%Bd$AA!tn&!%e:$1_Q=TQ9hO2Q!%B1%iQ1_fBfC!#J{&!#KQ&f!ss$SA!#hD&dQAB!$o65!#h>+!s+z!$1ta!'Y]:!$1kSf;!$=F&!$1q1]p!0t5&!$[/GK!|/$!$[/&;QQ@wQ@{!#]}gjQ3nQ4u!#]}Cw!#]}1AC!#]}-?!2'S+?IQ?N!#~d'Q!#~_,!#ML&!#~d0!#O2'AD!#~i4Q!#~d8!s95!#~nh!u~EAD!#~n3AE!#]/+?3!#]/1?3Q!'2f$O2SAFp+030!#]+-!$Yd48!v&%G!#]D$AH!#\b+AG!sq$SAIO2SA!%Of$Q!sG2!vl+!t?%KQ?uQAHQAJ!sO4!#\@,!sZ&1SALO2SAM!#]i$AH!#]iKAIQAM!#]ibAGQAG!#]i%AGO2Q;BQALQ!#}[M@0!y/8!#^N,ANQAK!#^Nq!s%;!#F2$!#U<-!#Tr,O!sE4<Q<z!sE+P!#Fy&!s/+O!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ+!#S]~!#S]~!#S]y!$k948_f:!$jL+!$k9'!$jo&5!%1[%:O2SAQO4!'gz2!sk&Z!%1j-SAR!$k>F!'[Vy!%EP'iO3SAS!#p|T!sg$AS!+a]$!#q/'AT!#TQv!&Y6%f!'#d$AUQ!%qML!u_+!'jW$93!'jL$AVO3SA!'$U$f!u5-X!u5~cQ:uO3SAYQ!'_q'2CO2SAZ!u@NAZ!+8o$A[Q3!+nQ0A\!u2w!t|&!w3I!vo&!tc/]!tc}!$nkI!yE%!tc0^!tcw!'ho$!x;J!x,%!'ho-A_!tc}!vHP!tc0`!tcC!#PlCk!sw,!sra!$dO$i!$dO'AV!s}h!%6d$i!srJ!%8Q:E!t4A8gQ!%|:-!t6-!sw:!$?1HA!$?1+!#_^+a!#_V~2Hi2^5__x1!#N4$!2xY&!s%<_Q1`f5O2SAb!#RR'f1f7O2SAc!$@%-QAc!#Qu2d!#]D%:P!sO%!sb$2Q9F!$sT$!#]d-:Q9Q!%{6%AeQ!%{+,1df;Q9UO2SAff4!sl+4!&b7$!#^R-A:f=O2Q!%zp&!%z9$=P!%z/%!#_D%^!#_],!tQ%!$so$;O2SAg!t'&?!#^2,9XO2Q2FQ1^Q=VQ1_f?f@!uT%h!v-%f<f=O2SAi!%z,$!+c&&>!#bN%!/nf%!#^[~!#^[I^!%:H1p!$JP$Xp+07FO!%:C,?!#VK$!+93&F!#^^$D!#^z,@W!#^a+:f=!2Ck$!+\|'40p+045p+049p+06np+073p!%6m%75OF!#\x,!$08~4Q?OQ!$jE&?S!$+D>RO1Q!$,3/SAl!$/`38O4SAm!$/`4A!$/`=AO3SAn!$/`'An!$/`3AoeQ>Be!'Zf3g03OS!s{/!%q\$!s~$O2SApQ=~Q2aQApQ>3!s/'5!s/'9!s/'<!s/'?!s/'AQ2eQAp!'T=3AqO4SAreQArg03P\SAsp,2fxQ1{g03QhSAtQ1|!s%~!s%~!s%~!s%~!s%~!s%47tO1SAu!'P82!s$~!s$~!s$~!s$<SAv!}Y$_Q3eQ2eQ2_O1O3SAwQ2aQ1?Q;kO1Q1]Q;kQ7e!$2Q$!s<2i!s<8l!s<8u!%wO%!s<%!~&,SAxQ;mQ=wQAqp+07:Q!%vr[5!s1,6Q!%vr-7!%vr17!%z=5!%y_770!%cp/!%w'?SAyQ7?!%w+$Q!3PS&78Q2Vg03S@SAzQ7yQ73O1SA{Q2a!v4$E!$nI%!s4+!'wt&!s9&;e!sB,!48^$!s4+1!s406!s407!s408!s4,]!s~'f!sF,7F!sF,u!sF'h!s/&>7!sA'oQ;iQ7y!#l,-|O2SA}!sG'l!sP,7eQ!sC%~!t5-M!tc/7N!s40O!s40P!s40Q!v+,g!s=-S!sK0T!s40U!s40V!s40W!s40X!s40Y!s40Z!s40[O1Q2e!z|%3!s$aSB0Q2ag03TISB1g03UOSB2Q!%{G%!'~u&u!'hm$B1QB2!%zF%29QA}!s=2!,`<$A~!'i+$B!|i+SB3QA!x>$=jQ!&/5'!&-|'!&-k'!&-Z'!&-I'!&-8'!&-#'!&,n'!&,]'!&,L'=!t1'!&,U'1}Q<@!ts%!s=0!uN&!sB8~!s=820!s=9!sk926!s=97!s=98!s=99!s=86z!s=87F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=%!&5X:!s$cSB!tA%}Q7!|s%}Q>2!s8'q!s8'8!s/';!s/'>!sA-eQ=}!~U,5!t%,!'vx&=}Q=}O2SB7Q!&-C$!t'%7rO!#3;$7O1O3SB8QB5!sX&!s%%;kQ1DO2SB9!-'d$B:Q;kO2SB;Q2sQ!s4$!s/$9Q6PQ2s!sV%!,j_$O4!#:k'4!#4z+!s^A]Q2dO4!$f[$7l!sYHgQ2@!sY+i!t4J1v!sY+e!ux&;!#?x,B<O9SB=Q;OQ3PQ2qg03VUSB>Q1E!+,F$2SB?!t$$!s9+Q!sU$O4SB@O2Q1JQB?g03W^SBAQ1{QAtQAvQ3eQAwQAxg03X_Q2T!#A-%!$|y$AyO2QAqO5SBBQ!+-W&8QB@O3dQ3fg03YkSBCQ16f0O1Q16!+9Y$!'};$6f2O1f1f0!+2Z'6Zf3f2O2!s/%!+1W$BD!#TB$!sI,!'d8$!s/$0O2!sc&6f3O1f!3Lv,SBEQB!+9g$6f4O1!t$$!sB&g03ZI!-PX%3f0n20!#P;&12!s-%0i2_2b!#RK$_i2`2b!2eu$`!s+$OSBFQ!uM4B!#Uj$_!s+$`!s+$OSBGf0Q1<Q2UQ1RQ2TO1SB!--M&2T!w=%!uM$!sK%!uO$Q1<QBHO2O3dO4i2a1HpB212aSBIf4f3!u/&L!-$W+1^g03ZmSBJ!&=`%;!&=`b6!s1,7Q!#El-!#Bu%!#El'8!s\/4Q!#El=1!sX,O2SBKQ!&=tMBLg03\2SBMQB=O1SBN!yL%^Q2^!#Vi%!9W>$3]6SBOg03^>Q;mg03_FO2SBPQBNO2O2Q2gO3SB!+5[+!yc%SBR!+36%!31$%SBS!#[P,0!w#%`ISBT!#V%%9QBLQB=O4!-+g4!349%7!349$SBU!-+j'0!+,i%!uD$aMSBV!uD&WO2O1g03bOSBXQBL!se$g03cVSBY!sJ&ZO3!-'P%!#^&&!-%:$!xt/Q!xo+<!xoc7!s1,8!xo09!xo29!s\/5!xo?2!sX,!&F>OSB[Q!x_0!x-+!w}+!/3|%SB\!w}2Q!wx+:QB[!wx:!/70%7!/70$SB]!wx5[Q!wk%QBXQB[!sv&!wY9!-2~I!0Cx%7!0Cx$SB^!-3%,74!-1,%SB!0r8%!-10Q!0Cr-7!0Cr+7!0Cr7!'$J';!}P%`!-10?!0Cu<7@!|Z%aO!-135SBb!v?&!-C]1!zv1>!zvc9!s1,:!zv0;!zv2;!{T6!zv3B`!zePc!ze=BaO3SBd!z\<<QBc!z\/!x}-!zB+c!zB/c!s\&!zB3!vl0?!vlc:!s1,;!vl0<!vl2<!s\/8!vl9!z'%5!sX,!~dReQBNf1!v}5!z>+A!~d'f!w-<=QBe!~d:?!}G&=!}0&g!}G-!wH&e!wH/e!sv&!wH1!~\J!0J'%7!0J'$SBhQ!~HZ!0Ii-7!0Ii+7!0Ii778!sD,O2SBi!~H@!0Il<7!7$m$Bj!~H9k!~H8!zT+A!zTc<!s1,=!zT0>!zT2>!{26!zT97!sX,!zTRlQBNf3!zT51Kf6f1O2QBjO3SBm!zQ<@!v5&B!v5c=!s1,>!v50?!v52?!s\/;!v59Bi!u|Pn!#4k/h!|I+4!|I'n!|I/n!un%!|I3!v`57!$~_$!z2$E!~<'o!vi<A!vi&C!vic>!s1,?!vi0@!vi2@!zV6!yx99!sX,!yxRp!#4_9C!#3J%A!#3J%q!w<+5!w<'p!w</p!sS%!w<0!#4]I!7Xw%7!7Xw$SBr!#4]Z!7X`-7!7X`+7C!#4]7<!sD,O2SBs!#4]?!7Xf<7!7Xf;SBt!#4Z7!zE29!zE-!1ps%SBu!zE<D!zE&F!zEcA!s1,B!zE0C!zE2C!s\/?!zE9Bs!z4Pv!~00r!yr+8!yr'v!yr/v!un%!yr1!v2/E!v2&G!v2cB!s1,C!v20D!v22D!s\/@!v29!y}%=!sX,!}QRw!}Q:G!|>&E!|>&x!v]+9!v]'w!v]/w!sS%!v]-!}OJ!0Pn%7!0Pn$SBy!}O[!0PT-7!0PT+7!0PT77@!sD,O2SBz!}O@!0PW<7!0PW;SB{!#?'8!yf'G!yf&I!yfcD!s1,E!yf0F!yf2F!zD6!yf9?!sX,O2SB|!yiP}!}-0y!yO+<Q!+a\-J!umcE!s1,F!um0G!um2G!s\/C!um9Bz!uYP~!{a/~p!z}$!{a0!{L3K!{L&I!{L%C0!v4+=Q1R!#z=$C1g03dYSC2Q!s%$!sV%?Zg03e[SC3Q2!/d/+7!:5l1O3Q@aQ!sJ,X!sJ9!+o-$!$gt4!4OK%!+o;$C3!#s;'!x|%A!tB,O2SC4O2O3SC!3mr$O3SC6!$e1'!un%!uT3!xb+K!xbcF!s1,G!xb0H!xb2H!|/6!xb3C4!xbOC7QA{!xb'C7!wc%B3O3SC8!xe<!/Np%7!/Np$SC9!v7+>QC1Q!xX/JQ?ZQ!xS2I!xSF!sJ4SC:!xV<I!x0%;!%}L$C<!x\7B!tK,O2O2SC=O3SC!/eH$!#5?&ef0O1QC6!0k]%C<!xD$!ut3!1wX%7!1wX$SC?!ut+?!ut3K!ut6J!utF!sJ5!%Bu%!uM4C!s|,!vF'@!uJ+012?f0QC;Q;<QC;O1SCAO6!{5'!w|6!w%$C;O1Q!v=%B!xq'BFQ!#jO&74QC!-r/&73!#jG174!#jG'C1!#jG%!#jB$!#C;&L!sM$3Q!:U9%<!sj$dO3QC1O3Q82Q1=QC1Q1=!w?5O!w?&!:-=$SCC!u7+Af0!w>0M!w>6!:,g/SCD!vK%E!wD6!sP2F!#3j,!z72L!sH%G!w`7E!tF,O2SCH!t>%!#6$$O3i2b1b!wh$bSCJ!#b9%!wb+!uk-!0eF%7!0eF$SCK!uk+@!wQ$!ul-L!ul6K!z+FK!#6O9!uc2!0e7$!u`6D!t:,!zB'!t|%O3g03fXSCM!#AiF!1y?%7!1y?$SCN!#AiZ!1x}-7!1x}+7!1x}77G!sD,!u4$!#Af<!1x}<7!1x};SCO!#Af2fAQCM!u~>!/WI%7!/WI$SCP!x`+B!#hO+!v7X!/W@-7!/W@+7!/W@77F!sD,!v7,!:KS:B!/='0fBQ2\O2!vW&!/W`41KfD!#Nz,!/Wf;SCQ!v]'QCIQ;Q!#4k&!~Z-!{m$I!v4]N!sd$!v5'LQCDO2SCRQ!}i$<SCS!un?AO5SC!,&X/fA!,%9$CU!ut&KO1O3SCV!uw3C!uw-!::=5SCWO2SCXO2SCYO2SCZf0Q;QQCSQCYg03g2!/D[W!uh&EQCRQCFQ6tQCGQCHQCHg03hD!sz]!yA$!v`'Q6sp!~x$?}OAQ@n!%~^&dQ1XQCRO1SC[!z10!sF+!#3{'C[!s?$!&en>!&eYa!+?G$!$j8$:w!$j8$C\!$^II9@!$][B!,8MH!t?+!$][$!%_RN_Q!%ub$!ve'Q4~O2Q4wQ1^Q?D!$\H%ef3!'U5%!$Y=3!%uN-!&k>2N!$W]$;p+07<!#=Z%!&jI'!%:Q&C!%1c%C[Q1hO2O2e!x6'xQCHQ!,9k$OH!zt$TQCXg03iX!|V8p+07OfAQ2fp+07Cf9Q3fO:!s_$VQCW!#>V%!|:%O!#3a%=!|Y%f0!#3l-!#<A$p+07AQCUf9Q2\Q3P!$#n$Q2\Q2!1T1&6!}E%f;f1g03jgf1Q2fQ2fQ3ff0O5O2i2c2Hr!sv$c!s+$0!$VW$SC]!s/%i2d3Hms!v3$d!#@s$!s2%i2e4__r!%po$e!sb$di2f4Hinv!s4$f!&0m$n211100001012!s/$0!#K8$ai2g3Hf!tK%g!sSEh2H!:Wo$h!sRC!#9x%!sL&0!sL-12>000i2i1e!u-$ii2j4Hsok!s4$ji2k3Hfb!s3$ki2l3Hv!s3%li2m5Hpin!v#%mi2n4Hsc!%z$$ni2o4Hsc!%8C$oi2p2Z!tX%pf0O1Q2xQ78O1!,=|,!-}8'!,;_'!,;q'!,<''!,<='wQ2gQ7xQ7u!,>9'4SC^!$4_'3SC_O3SC`O3SCaO3SCbO3SCcQ!-zyHQ!-zt283Q86Q88Q!-x9@!%GkA1!%544@!%^63B!+:X$CdO!%[5'C!,h6&!s/>!%c{-!sy3C!+A1$Cf!sy-g!sg'g!sg=!+@S6!sk%!so-h!so<!-p|%OO2SCi!t'4!'3|'CQ8QO3SCj!s}0k!s}'!s/4!t-+!s{,:!s{4!u$/j!#Ra,!%ak,!vtG!w@Q@!vW@d!vW2l!w?F!%d<,!+F7$!sf-m!sf4V!so@l!sf2n!u?'!s/>!t2'!t{+!vSk!sw,m!tUF!t^~!t^'!{v4!{?5!sAH!t:A!%36~!%36L!%1f=!&uy,^O4SCof:Q9~O4SCp!&uj18]f4QAQ!&vF-Z!%2J-!#;x$q!#C-Ag03l2SC!%1@U:=Q3bQ3!,gr&O6SC!+C/D!+D_~!+D_'!#DD98tQ8rO7SCt!sg[wQ8uO7SCu!sgZ=6Q8xO7SC!+F-D!+Ed~!+Ed~!+EdW!&\I\!&ue+Cw!&|M:?O6SC!w=$!+I{+!-c2>O!%`yx^!s+$!'};]1!/;N&6!/MK$3J!#Jn$SCz!%#Z+8!%^H$C{!-9m/=F!+cG$O2SC|Q?HQ?H!'|s+S!%b#&C}Q!-b&,>Q!%aj,SC~Q1^fBQ1_Q=N!s;'D0Q3DQ!-a/$=P!-`v%D1!%$B&[!%`0/!%aK+SD!%aN/;7O2!-`#&9b!%aK$SD3!%aN+!%_|'fBQ66!%%t&SD4!%%w&@!sI05{!-bR'D5Q!'68$A!&vs$wO2SD6!%%q%BO2SD7Q1^Q2kfKO2SD8!s@&@O2SD!->y&C!#OM,1ef!49C%D:O2SD;Q2kQ1!%b7+DO2SD<O2Q2m!#OX1!s+~!s+-!%&A[!s+$!+Hh9jQ77!'{<$D=!+HaA!,c_$!-=+;p!-a/12!-a1]40p!-a66Q!#S6-!,e$%9ueQ!-\p2CbQ!-Wa1Ca!-WaW9zQ9{Q!-Vg?!#K\T=!-Vm,D>!sE&!s/]!#A+8!#?l1!#?G3!'63+AQO4SD?f2Q!%Iq$SD@!#[EB!#?8V8c!#?82DA!#>&\:3O7SD!+8pC!%x-D!&|uD!+:j~!+:j`!-P&%!/5l'DCQ=6O7SD!'Pd+!-Nn0!#;C~!#;C1!#;:O7!#;:1DE!&}'$9JO2SDF!#__%!+8l+9!%;T&!+8S$Vf:O2SDG!%;W':T!%u5&A;!+ww/;2f>O2SDHQ1_Q9\!'O7&^Q=WfCO2SDIQ>rQ!'NW$;9QAiO2SDJQ!'Ne%jf;!%s4n!#7vmf0Q!#7e%5!#7YN!#7T+p!-M_/f2p!-MaB!#7H$!#7C-H!#7C5:[eQ!-LP2C`!,|R+!-KG&!#6CTA!%i/,DK!#5e&!s/=!&?>-!si+!s/&!'fO-!-K?1D!/PG4AQ:c!sE+M!t6'!s/PL!t~E!s/QM!s/j!t^~!t^~!t^EL!tUa!wvJ!#<x0SDN!#='2!s$~!s$0!%aiB!/Ls%!'l>/D?f3QARO4SDOO!%a6C!#=RD!-HqD!-GED!-F&D!-DgD!-C>D:!#V1ZDCQ8tO7SDP!#<^+|!#<^~!#<^1!#63CDE!#NI+3!#PJ$DQ!#PJ0I!-;]-!-<W$9I!'d^/;1!-c;/A8!-<744!%RF$6!#OM%Ef4!sf/5f=O2SDR!sB$S!'GN/=Q!,68&C{!+M:+=WfAO2SDS!t,&=!$2U,DTQAjO2Q=WQ!'dk,!&32-1dQ>t!#O=-df=!+%n/f!4rt%DUQ>t!#=d~!#=dN!#=X$!#N63Q77!-<GR2!-<I@!#=O4!%Qo-;!-3h';@eQ!-:}2C_Q!-2Z-!#rq+f0Q2xQ;HO1!-2<2C^O4eQ!-2/0Q!-2&9CcO3O4SDVeQDVQ!-1}$!-1m'C^Q;NO3SDW!-1-5DWO4SDXeQDXQ!,|e';uQ<RQ!,ii-!,b%-!,]u-!,Z,-!,Uq-!,Q?D!#@GS!,QE+G!,QE/D!/`$&!s/~!s/~!s/~!s/~!s/~!s/~!s/3!#o]~!#o]U!#nTCQ!#maf!,PhD!,OwD!,O-~!,O-DtQ!,NIF!sd:CwQ8w!sd-!,M82!#U@~!#U@'!#5UFCzQC|Q3DQ!,Ll$9I!'^-/<p!#?B/=I!#i@&!sF&?M!,Lb&9N!%ii/:T!+f;&9S!#U82=O2SDZQ1_Q=!'}I'^fA!#Tn$!,L{%DI!sb$UQ>qO2SD[QDJ!sF%!,L~_!#>Nm!s+$If0Q=Z!,MA;!+_o$!+d[/!,M5>5!,M7E43p!,M<+G!#U$/!,M<6!,LW6!#;YJ!/xO'!s/?!/}W=!$&\'!,Jl4BQ!/~z$O!#Tv+\!so=V!$'V6!s/%JQ<~O3SD]!sr0!+;Z&!s/5!s{6;!#Vv>!t#'O!$/d1!v:H!s/GS!vUF!+@04O!$-N,!ul+_!sz'!/~`E!sS,S!uH{!t^~!t^P!z`4!z%5!sAG!t:B!#=z~!#=z~!#=z_!$+]f!$+>D!$'wD!$'X~!$'X~!$'XzC!,MFC!,J`~!,J`Z@O6SD`!,J`0!,J'FO!$+`~!$+`5i2q4__p!/iD$q!#<HP!#BL$!$+1$C}QC~QD0QD1QD2QD3QD4QD5QD6QD7QD8QD9Q!$$r&fPQD!6a=$fC!,JG~!,JG4!s+/!$$os!s+$qf0Q=8Q=Z!$$mB!#B+4!#Ar'!,JS55!,JU]!#BD$!,JZ3R!#BN5BQ<JQ!,Fs7!,FF6!#pVT;Q=;!#=y'!+U^&!s/~!s/~!s/~!s/%!#A{-!$'I,!/8R&!s/>!$Jd5!+[^?!#Bf'!#EU$c!#<q,!tB%d!t#4!#CU6!s_'!s[&!$Fj&!s/6!u1=!'/x'!u^G!s\b!s/,!ty>d!tCI!#Ah~!#AhU!$/{D!#paD!'%+DD!$,>Z8w!,G2$Df!sgZ=6!,G2$Dg!u<D!u^E!,DN~!,DNd=DQCx!#ZX[DCQD`!#?i-E!#?[~!#?[J!#?SV!#sd':M!$pA$_Q:K!#ZD$SDhQA6Q!0$1,3Q!0$#,!$Dx$!'#@,9R!$1#,;O2SDi!sB,V!#s_&1df6Q!/~s+!sF'[!&F<,=O2SDj!#sf-!$E<%A?!&Fq2AO2SDk!sB$A!&Ft&!$j`$!#sA$f?O2!<$:$^Q1i!<&Q$!tR$@!#t=-lQ1efA!$l9%Q2AQ1!/}f+A!s{%jf?!,B-x!#Ar~!#Ar,Z!,BI;!#AiA!#\y2!$A^+!,BNT!#]/,!,e@9!,>w9!,7<%Q!,3E%!,0a&Q>0Q>HQ!+y}-!+t]4>ZQ!+sg$>\Q!+sD&!'L5G!+qT=!+q]5!'G<4AQ:dO3O3SDm!#[_0!$45>G!+s#%!sX;!#]u,!+sP-D!$`N&!s/+!sY,C!+sG,Do!sN'!s/=!unB!#=&H!$-<7Co!+Ai%SD!$Ea+>bf9Q!&h?H!#W6E!#Vle!+rQD!+q6D!+obD!+nGf!#mn=n!#:<,!+kZ2O!-<+~!-<+<Cz!':?%!#7d$>n!-:i,!$,b3;0!$U\$Q!#mM$!$,b'!#m&$9!+MH,!$,j$=N!#n2%>mQDSQAgQ=U!'7z%!+M3&!5e-%!'7w&!+MD%SDq!#7n~!#7nO=!$T;$BK!$T;%r!#7O0BK!+kI7!+k:97!+k<B45p!'786!#mG/Q>yO4Q>zQ>{O6Q>}eQ>~eQ!+ea9?2Q!+d]$?6Q?!0&g[N!$&/-s!#4K&!s/~!s/I!#5M]8[f2Q!+c:/!+P8$`!#5JF!#JpD!+bp~@!#3P0!tP;!'NHD!'Jq~!'JqM!$=<,!+\I4O!'I8~!'I8E!#5w'!%1{&f3!#GM$!#|7&E!+[_'S!#G//!&h4$U!sS&!$Rb,;5!$RI$tQ!#Hd$!$<e1!#H}%9\!$<e&j!+z5&DuQ1^Q=VfCO2Q?GQ;9QAhQ!#6%~!#6%R!s+$If0QDr!+\b2QBKp!+\eL7!+\gG!#6',!#5~%!$RI/SDv!%-#Y!$Jm@!$J]+!#3`1!#Aw,D?f:!$`E'w!#3Vd!#V~D!#V_D!#V@D!~p~!~p-!#Tn<!#UT/!+\B0O!$r}~!$r}`DEQDF!+\Q$!$^H&?!$^H'Ae!~Z+!$]s$A;!#A],t!~I&!,`3'=WfDO2Q!$/^%_!%Z]$!0+U$!$G`-w!#RSc!$nrvDr!#R+9!~Z'!'R,Q7p!+\tB!~`%e!~[8x!&qG,?SeQ?TeQ!+[#6?WQ?\Q!+VS-?!+/z0sQ29Q?gQ?i!++D%!+M]'Q@2Q?t!'IXj!z$0!'Pm3!$V/3!%-2+!'8[$3O2!%,l$!'9,'!,0L-Dy!#43B!+@+,!sH:!$mtWk!$mt3z!#3#Y!$k9F!,@i'D{!#zM:5!+}N/@SO8O8SD|!#3eS!#Mq0@U!$jQ%3!$jQ0Q1^QA7f!6jd&_f3!'#=$jf4QDQO!+FO2D}!}X@!#KS&|!#KS%~QB|Q!+Ao&fEp+04CO7SE!'Y3-!&{9~4Q@[eQ@\eQ!+>96@_Q@cQ!+;0-!+9d6@fQ!+6-'!+5`+!+2jo!|h@!|$F!$^++!y>eqQ!xRCQ!x,~!x,4seQ@teQ!+/6<!+--$@zQ!+,H0!#{WV!#PR+E1!sE3CiQ@}!sE+!#_J&!s/,1!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJw!#~T-!']~+E!'}p&!s/,!t+5!sJF!t+,!+0M=!$#c4O!-i7$E!-e23E5!t#4!%L86E!#hR-SE6!u:=6!s/4!u^X!sA+!$%B-!#jV'SE7!t+i!sJH!t:~!t:4!sJ>!vxG!sA+5!t:a7!sJ7!'Y0~!'Y0~!'Y0y!#Saf!+-1~!+-1+!%5%~!%5%+!#a'D!+,@~!+,@p!%5C,!+'c<O!%5O~!%5OWDEQDhQAgQAg!$','9S!$&~+QAbQ1_Q=M!$'9,A!#U]$!-G=0A<!%H,'_!+&u/A=!079/>qO2!$vf1f?QDTO2!$'%'Af!6VX-A@!==;$!sP$C!%Hj$!$'~-DU!sF05{!++E'!%HF'IO2Q!%H9$DlQD:!$'#+kQ1_fDfE!uc'!#r8'BfCO2SE!u/+QE8!#Ww1!$FZ~!$FZ7!#XQm!#XK+!#XHi!+'QX!#sD9O!{v$!+'V3!+&2;DvQDxQ!+#O$!+#++!'zlo!|VE!#J`'!#=n~!#=n&!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJQ!'zF~!'zF~!'zF~!'zF2;Q!1eP/!'zA2;O2O!'z>$!%?dF!'ytD!'x@D!#h-D!'vuD!'u3D!'spD!'rUD!'q:D!'owD!#vK:{!%#m0!'km4!#G`zi2r5__x1!'85$!&0a$=!#>,GAbQAd!#jd%:!#jd1!#Ep$:Vf3!#Ep'3!%j>$!#F8-Aff>O2Q!$Kj,A:!-g\/=I!sX3<f?O2Q!$K`&!$K=%?!'l^+!+K`$AAf!73}'2A!#wI$uQ1_Q9gQ>qO2!1If&AQ1_fAf!6qd'=X!$K+$!-g,$ef@!&8i'!#Fl{!#FT`!=f>$=f0QD~!#FH1|p!'kH1!'k9NE!'k;@4Cp!'k@6!+~6-!'k@~!'k@+AleQAmeQ!'i\:Q!'h?$Q!'h:+!'Cd%!'_1$2gQ!'_1+E9Q!']t3!'[l;Q!'[g%5O1SE:QB0Q!'To$B4QB6Q!'Hj$B<O9SE;QDWQ3PQ!'E[3!s@$O4SE<O!'E[%Q!'EV1!t`%!'E8/E<!'E8$Q!'AI<QBJQBLQBMQE;O1SE=!'>q7QBOQBPQE!#P8$2gO3SE>Q!'>=3Q!'>80E;!&fa+!'=v6QBV!tD&?!&dW'!'=l$QBY!s@&@O!'=gHB[Q!u20E>Q!';,B!tm/!':k7!te-!':k%!t]:!&o,>!':Q06!':Q&EAO3Q!'8<BBc!uK5!'5tA!uK/!'5t7!uK-!'5t%!uK4!tL'eQE=!'3Q,E>Q!'3:B!tL/!'2x7!tL-!'2x%!tL2!vi@hQ!vU%!'0I;BlQE=!',~,E>Q!',j?Bn!u%0!''X7!u%-!''X%!u%3!t:,!'';>Bp!t:0!'$V7!t:-!'$V%!t:0!v;@r!v;&!&~&;E>Q!&}e?Bv!to0!&{S7!to-!&{S%!to1!&{S0Bw!sx0!&xn7!sx-!&xn%!sx-!ug@y!ug&!&vBCB}!tU0!&st4B~!tU/!&qb%!tU0!&Xv$!&qH25O1SEBQ!&oM+EC!&oMDC7QE:!&a2$!&m'1!&gk/EBQ!&jo7EC!&jo5!&jU/EBQ!&i,7!&h}:EBQ!&hj86QEB!&hj&5O!&hj16!&hj'EB!&hj=5!&hj,5!&hj$EB!&hj'EBQ!&f-$6!&f-,!&el06Q!&d-'Q!&d%=CN!x|%!&aXI!&a>06!&a>+!&^aG6!&^a,CZf0Q!&Q|&!ux$!&Qu/!s+$!&Qm%!s+$f!&PdGg!sLH!&QXc!tl$i!s+$j!s+$!&QW$l!s+$m!s+$n!s+$o!sp$pf0O1n10212b12001021112i1112!#bf$!&Q}$!7RYI7!5$L%7!wD%!#8~,!2kx$hp+06!5$L`7!5$L-6!5$L+6!5$L271!2kg?!5$;<7!5$;Mei2s3A1!,Qf$si2t3C1!#NZ$ti2u3C4!wW%ui2v3C6!yd%vi2w3P2!x?%wi2x2P!#N{$x!xE+0!xk9i2y2P!tJ%y!xq7!sR1z2P!#P%$z!sR?2!sR${3FRI!s3${i2|3Pz!;E_$|i2}3Pz!{`%}i2~3Pi!yU%~i305Pstr!yj$30i312PS!s2$1i323MO!s?%2i331T!s1$3i343MZ!s>%4!s9'53_H!uu$35i363HGR!s3$6i373_H!u7$37!ucD383_H7!sS$8!sSE93_H6!sS$9!sSE:3_H5!sS$:!sSC!x-D3;3_H4!ss$;!sSE<3_H3!sS$<!sSE=3_H!y1$3=!sSE>3_H1!sS$>!uwE?3_H!s3$3?!sSE@2_H!sR$@!z3D3A3Hfl!xv$Ai3B3HIN!s`$Bi3C4HOUT!s4$C!uDED5H!zG%013D!tqEE3HPB!sS$E!sSEF3HHD!sS$F!sSEG3HPV!sS$G!sSEH2HW!sR$H!sREI2HS!sR$I!sREJ3Hsp!sS$J!sS=i3K2RF!wB$Ki3L2Ch!s2$Li3M2Cp!s2$Mi3N2Cw!s2$Ni3O3Hol!s}$Oi3P3Hao!s3$P!weEQ4Eout!sT$Q!sTER3Ein!sS$R!ubES2Lh!sR$S!sRET2L!v5%T!sREU2Lw!sR$U!{+EV2HC!sR$!xh%<i3W2MF!s2$W!t8C!sL$=!sLH!}_FX3HR!tY%X!sSC!wNC!sl$?!sLH@!xBEY2Zs!sR$Y!sxHL!v/HM!sLHN!x/C!v{%i3Z2MP!s2$Z!w/E[2M!}E%[!tRH!#65E\3Hpb!sS$\!syH@!syE]3Har!sS$]!sSE^3Hsc!sS$^!sS'1!{X<_4El!2#5$3_i3`3Eh!s3%`!xxEa3Ew!sS%!zA>i3b3HS!#;@$bi3c3HRZ!s3$c!t/Ed2H!#8&$d!u>+0!u>;e3AN!t#%ei3f3AN!xo%f!t4Eg3AN!xp%g!yvCi3h4AG!#Ch$3hi3i3AG!tC%i!w]Ej3AG!t6%j!t6Ek5Wlbs!s5$3ki3l2N!#=y$li3m2N!sz$3m!uREn2R!zH%n!sREo2C!sR%o!tm=i3p1a!tc$pi3q2SN!s2$q!s]$>i3r2A!#>5$r!t=C!sL$?!|,e!vL%s4_H1!#D`$!zO%q!ueEt4_H1!#Dg$t!sTEu4_H1!#Dh$u!sTEv4_H1!#DI$v!y/Ew4_H1!|0%w!sTEx4_H1!#DK$x!sTEy2R!wX%!#K&D3z4_H!#sB$3z!sTE{4_H!+`i$3{!x6H5!sLH7!sLH8!sLH9!sLH:!sLH;!sLH<!sLH!#>ci!sL$!|Rl|2C!~+%|!sX$z!s+$|!t+H!xn~!xn~!xn~!xn~!xnz!sL%i3}2AG!s2$}!sXK~2G!#U/$~!tXCi402G1pB0140!sRE12G!s2$41!tXCi422Hb!sR$2i433H!7y=$43i443Hp!sl%4i453Hg!{=$45i462EN!s2$6i472GA!s2$7i482GC!s2$8i492E!v'$49i4:3P!#7J$4:i4;3P!#7%$4;i4<3P!#64$4<i4=3HR!sZ%=i4>3HDI!s3$>!uL$5i4?1h!s7$?i4@1!t7%@i4A1!tZ%Ai4B1E!s1$Bi4C1!sp%Ci4D3beg!s3$Di4E1Y!s1$!$+6$Ni4F2m!tO%Fi4G4regs!s4$Go").
Qed.

(** +0xaec, the loop's end (a2 = beg, a0 = strm): HCRC_UPDATE(beg)'s crc32 call (ra := +0xb14); else gzindex := 0,
    status := COMMENT_STATE, +0xb2c *)
Definition nm_end_pc (h : gz_header) (Y : deflate_state) (beg : Z) : word :=
  if negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) then ((waddr! AddrP.f_crc32_z) : word)
  else ((waddr! (AddrP.f_deflate + 0xad4)) : word).

Lemma nm_endp : forall regs m1 m Y beg G E N C h,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 12 = zw beg -> getr regs 10 = zw strm ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= beg <= ds_pending Y -> ds_pending Y < 2 ^ 31 -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xa94)) : word) m s6p_rom) (mkst R (nm_end_pc h Y beg) M s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS R
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = false ->
        DI m1 M (set_status (set_gzindex Y 0) COMMENT_STATE) /\ getr R 10 = zw strm)
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = true ->
        M = m /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xabc)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending Y - beg))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y beg G E N C h HDI HRG P12 P10 EG GC GA Hb Hp Had.
  hcrc_cell GC GA HDI m1 m Y h Chc hc32 Ehc32 Rhc32.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPImg.psegs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_buf C16. zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 6%nat A16.
  unfold nm_end_pc. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb andb].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 37%nat); (10, EVar 35%nat)] 100%nat
      [true] [RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31)] [G; beg].
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; split; [eapply DI_st_status; [eapply DI_st_gzindex; [exact HDI | reflexivity] | reflexivity]
                             | (reg1 HR Hfr)]|].
    split; [intros Hc; discriminate Hc|]. (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec beg (ds_pending Y)) as [Lb|Lb].
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 37%nat); (10, EVar 35%nat)] 100%nat
        [false; false]
        [RVal (EVar 36); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)]
        [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 32); (39%nat, 2 ^ 31); (40%nat, 2 ^ 63); (41%nat, 2 ^ 64)]
        [G; beg; hc32; ds_pending Y; PB; cs_adler (ds_strm Y)].
      all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc; discriminate Hc|].
      split; [intros _; split; [reflexivity|]; repeat split; (reg1 HR Hfr)|]. (fr_weak Hfr).
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 37%nat); (10, EVar 35%nat)] 100%nat
        [false; true] [RVal (EVar 36); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 32); (39%nat, 2 ^ 31)]
        [G; beg; hc32; ds_pending Y].
      all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; split; [eapply DI_st_status; [eapply DI_st_gzindex; [exact HDI | reflexivity] | reflexivity]
                               | (reg1 HR Hfr)]|].
      split; [intros Hc; discriminate Hc|]. (fr_weak Hfr).
Qed.

(** +0xb14 (back from the crc32 call with a0 = the crc): adler := a0, a0 := strm, gzindex := 0, status :=
    COMMENT_STATE, +0xb2c *)
Lemma nm_end2p : forall regs m1 m Y v,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 10 = zw v -> 0 <= v < 2 ^ 64 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xabc)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0xad4)) : word) M s6p_rom)
    /\ DI m1 M (set_status (set_gzindex (set_strm Y (cset_adler (ds_strm Y) v)) 0) COMMENT_STATE) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS R
    /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y v HDI HRG P10 Hv.
  open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) Z96. apartF 1%nat 6%nat A16.
  runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 36%nat)] 100%nat
    (@nil bool) NoReads [(36%nat, 2 ^ 64)] [v].
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_status; [eapply DI_st_gzindex; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv] | reflexivity] | reflexivity]|].
  split; [(hregs_via HRG Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

(* ===== the NAME loop from its head +0xa10 ===== *)

Definition str_res_pc (r : (deflate_state * Z) + deflate_state) : word :=
  match r with inl _ => ((waddr! (AddrP.f_deflate + 0xa94)) : word) | inr _ => ((waddr! (AddrP.f_deflate + 0xd98)) : word) end.
Definition str_res_st (r : (deflate_state * Z) + deflate_state) : deflate_state :=
  match r with inl (s1, _) => s1 | inr x => x end.

Lemma nm_loopp : forall n regs m1 m Y beg G E N C h l,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 12 = zw beg -> getr regs 10 = zw strm ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_name h = Some l ->
  SI Y beg -> PBL < 2 ^ 31 -> 0 < PB ->
  0 <= ds_gzindex Y <= Z.of_nat (Defl6x_1p.nul_len l) -> Z.of_nat (Defl6x_1p.nul_len l) - ds_gzindex Y < Z.of_nat n ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x9c0)) : word) m s6p_rom)
                       (mkst R (str_res_pc (str_loopm n h l Y beg)) M s6p_rom)
    /\ DI m1 M (str_res_st (str_loopm n h l Y beg))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS R
    /\ match str_loopm n h l Y beg with
       | inl (s1, beg1) => getr R 12 = zw beg1 /\ getr R 10 = zw strm /\ SI s1 beg1 /\ ds_gzhead s1 = G
       | inr _ => True
       end
    /\ (forall r : reg, reg_in r NM_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  induction n as [|n IH]; intros regs m1 m Y beg G E N C h l HDI HRG P12 P10 EG GC GA EN HSI HPL UPB Hgz Hfu.
  { cbn in Hfu. lia. }
  pose proof GC as (G0 & G1 & _).
  (* the copy and what follows it, from +0x9e0 *)
  assert (CP : forall regs' m' Y' beg', DI m1 m' Y' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS regs' -> getr regs' 11 = zw G -> getr regs' 12 = zw beg' ->
                 getr regs' 13 = zw (ds_pending Y') -> getr regs' 10 = zw strm -> ds_gzhead Y' = G -> SI Y' beg' ->
                 ds_pending Y' < PBL -> 0 <= ds_gzindex Y' <= Z.of_nat (Defl6x_1p.nul_len l) ->
                 Z.of_nat (Defl6x_1p.nul_len l) - ds_gzindex Y' < Z.of_nat (Datatypes.S n) ->
                 let r := (let val := buf_get l (ds_gzindex Y') in
                           let s2 := put_byte (set_gzindex Y' (ds_gzindex Y' + 1)) val in
                           if val =? 0 then inl (s2, beg') else str_loopm n h l s2 beg') in
                 exists R M,
                   msteps DPImg.psegs (mkst regs' ((waddr! (AddrP.f_deflate + 0x990)) : word) m' s6p_rom)
                                      (mkst R (str_res_pc r) M s6p_rom)
                   /\ DI m1 M (str_res_st r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS R
                   /\ match r with
                      | inl (s1, beg1) => getr R 12 = zw beg1 /\ getr R 10 = zw strm /\ SI s1 beg1 /\ ds_gzhead s1 = G
                      | inr _ => True
                      end
                   /\ (forall r0 : reg, reg_in r0 NM_CLOB = false -> getr R r0 = getr regs' r0)).
  { intros regs' m' Y' beg' HDI' HRG' Q11 Q12 Q13 Q10 EG' HSI' Hlt Hgz' Hfu' r.
    pose proof HSI' as (HY' & Hb' & Hp' & Hpbs' & Had' & Hby' & Hlen').
    destruct (nm_copyp regs' m1 m' Y' beg' G E N C h l HDI' HRG' Q11 Q12 Q13 EG' GC GA EN Hgz' ltac:(lia) ltac:(lia) ltac:(lia))
      as (R1 & M1 & Hms1 & HDI1 & HRG1 & A12 & Hfr1).
    assert (A10 : getr R1 10 = zw strm) by (rewrite (Hfr1 10%bv eq_refl); exact Q10).
    set (s2 := put_byte (set_gzindex Y' (ds_gzindex Y' + 1)) (buf_get l (ds_gzindex Y'))) in *.
    assert (SI2 : SI s2 beg') by (subst s2; apply SI_copy; [exact HSI' | lia]).
    assert (EG2 : ds_gzhead s2 = G) by (subst s2; rewrite DeflateSetters.gzhead_put_byte; dsred; exact EG').
    assert (Gz2 : ds_gzindex s2 = ds_gzindex Y' + 1) by (subst s2; unfold put_byte; dsred; reflexivity).
    unfold nm_copy_pc in Hms1. subst r. cbv zeta.
    destruct (Z.eqb_spec (buf_get l (ds_gzindex Y')) 0) as [Z0|Z0].
    - exists R1, M1. cbn [str_res_pc str_res_st]. split; [exact Hms1|]. split; [exact HDI1|]. split; [exact HRG1|].
      split; [split; [exact A12 | split; [exact A10 | split; [exact SI2 | exact EG2]]]|].
      intros r0 Hr. frx Hfr1. reflexivity.
    - pose proof (buf_nz_lt l (ds_gzindex Y') Hgz' Z0) as Hlt'.
      destruct (IH R1 m1 M1 s2 beg' G E N C h l HDI1 HRG1 A12 A10 EG2 GC GA EN SI2 HPL UPB ltac:(lia) ltac:(lia))
        as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hpost & Hfr2).
      exists R2, M2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|]. split; [exact HRG2|].
      split; [exact Hpost|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  change (str_loopm (Datatypes.S n) h l Y beg) with
    (let '(s1, beg1, stop) :=
       if ds_pending Y =? ds_pending_buf_size Y then
         let x := flush_pending (hcrc_update h Y beg) in
         if negb (ds_pending x =? 0) then (x, beg, true) else (x, 0, false)
       else (Y, beg, false) in
     if stop then inr s1
     else
       let val := buf_get l (ds_gzindex s1) in
       let s2 := put_byte (set_gzindex s1 (ds_gzindex s1 + 1)) val in
       if val =? 0 then inl (s2, beg1) else str_loopm n h l s2 beg1).
  destruct (nm_headp regs m1 m Y beg G E N C h HDI HRG P12 P10 EG GC GA Hb ltac:(lia) ltac:(lia) Had)
    as (R1 & Hms1 & HRG1 & Hne & Hcr & Hfl & Hfr1).
  unfold nm_head_pc in Hms1.
  destruct (Z.eqb_spec (ds_pending Y) (ds_pending_buf_size Y)) as [Eq|Ne].
  2: { destruct (Hne Ne) as (A11 & A12 & A13 & A10).
       cbv beta iota zeta.
       destruct (CP R1 m Y beg HDI HRG1 A11 A12 A13 A10 EG HSI ltac:(lia) Hgz ltac:(lia))
         as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hpost & Hfr2).
       exists R2, M2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|]. split; [exact HRG2|].
       split; [exact Hpost|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
  (* pending_buf full: HCRC_UPDATE(beg) and the inlined flush, back at +0x9cc *)
  assert (FL : exists R3 M3,
             msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x9c0)) : word) m s6p_rom)
                                (mkst R3 ((waddr! (AddrP.f_deflate + 0x97c)) : word) M3 s6p_rom)
             /\ DI m1 M3 (flush_pending (hcrc_update h Y beg)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS R3 /\ getr R3 10 = zw strm
             /\ SI (hcrc_update h Y beg) beg
             /\ ds_gzhead (hcrc_update h Y beg) = G /\ ds_gzindex (hcrc_update h Y beg) = ds_gzindex Y
             /\ (forall r0 : reg, reg_in r0 NM_CLOB = false -> getr R3 r0 = getr regs r0)).
  { unfold hcrc_update. destruct (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y)) eqn:Ec.
    - destruct (Hcr Eq eq_refl) as (A1 & A10 & A11 & A12).
      apply andb_prop in Ec as (_ & Ec2). apply Z.ltb_lt in Ec2.
      destruct (call_crc_pbop R1 m1 m Y beg _ HDI HRG1 A1 ltac:(apply ret_ok_even; reflexivity) UPB A10 A11 A12
                  ltac:(lia) ltac:(lia) Had Hby)
        as (R2 & M2 & Hms2 & HDI2 & HRG2 & B10 & Hfr2 & Rcr).
      destruct (nm_crcretp R2 m1 M2 Y _ HDI2 HRG2 B10 ltac:(lia)) as (R3 & M3 & Hms3 & HDI3 & HRG3 & C10 & Hfr3).
      assert (Ecp : set_strm Y (cset_adler (ds_strm Y) (cs_adler (ds_strm (crc_pending Y beg)))) = crc_pending Y beg).
      { unfold crc_pending. dsred. destruct (ds_strm Y). reflexivity. }
      rewrite Ecp in HDI3.
      assert (SIc : SI (crc_pending Y beg) beg) by (rewrite <- Ecp; apply SI_adler; [exact HSI | lia]).
      pose proof SIc as (HYc & Hbc & Hpc & _).
      destruct (nm_flushp R3 m1 M3 (crc_pending Y beg) HDI3 HRG3 C10 (fp_pre_HI _ HYc ltac:(lia) HPL))
        as (R4 & M4 & Hms4 & HDI4 & HRG4 & D10 & Hfr4).
      exists R4, M4.
      split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
              eapply msteps_trans; [exact Hms3 | exact Hms4]|].
      split; [exact HDI4|]. split; [exact HRG4|]. split; [exact D10|]. split; [exact SIc|].
      split; [unfold crc_pending; dsred; exact EG|]. split; [unfold crc_pending; dsred; reflexivity|].
      intros r0 Hr. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
    - pose proof (Hfl Eq eq_refl) as A10.
      destruct (nm_flushp R1 m1 m Y HDI HRG1 A10 (fp_pre_HI _ HY ltac:(lia) HPL))
        as (R4 & M4 & Hms4 & HDI4 & HRG4 & D10 & Hfr4).
      exists R4, M4. split; [eapply msteps_trans; [exact Hms1 | exact Hms4]|].
      split; [exact HDI4|]. split; [exact HRG4|]. split; [exact D10|]. split; [exact HSI|]. split; [exact EG|].
      split; [reflexivity|].
      intros r0 Hr. frx Hfr4. frx Hfr1. reflexivity. }
  destruct FL as (R3 & M3 & Hms3 & HDI3 & HRG3 & F10 & SIu & EGu & Gzu & Hfr3).
  set (u := hcrc_update h Y beg) in *.
  pose proof SIu as (HYu & Hbu & Hpu & _).
  pose proof (fp_counts u HYu ltac:(lia)) as (Fp & _).
  pose proof (fp_keeps u HYu) as (_ & _ & Kg & Kz).
  destruct (nm_fretp R3 m1 M3 (flush_pending u) G HDI3 HRG3 ltac:(rewrite Kg; exact EGu) ltac:(lia) ltac:(lia))
    as (R4 & Hms4 & HRG4 & Hz & Hfr4).
  assert (G10 : getr R4 10 = zw strm) by (rewrite (Hfr4 10%bv eq_refl); exact F10).
  unfold pend_pc in Hms4. cbv beta iota zeta.
  destruct (Z.eqb_spec (ds_pending (flush_pending u)) 0) as [Z0|Z0]; cbn [negb].
  - destruct (Hz Z0) as (A11 & A12 & A13).
    pose proof (SI_flush0 u beg SIu HPL Z0) as SIx.
    pose proof (wf_lbs _ HWF) as Wlbs0.
    destruct (CP R4 M3 (flush_pending u) 0 HDI3 HRG4 A11 A12 ltac:(rewrite Z0; exact A13) G10 ltac:(rewrite Kg; exact EGu) SIx
                ltac:(lia) ltac:(rewrite Kz, Gzu; exact Hgz) ltac:(rewrite Kz, Gzu; lia))
      as (R5 & M5 & Hms5 & HDI5 & HRG5 & Hpost & Hfr5).
    exists R5, M5. split; [eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|]. split; [exact Hpost|].
    intros r0 Hr. frx Hfr5. frx Hfr4. frx Hfr3. reflexivity.
  - exists R4, M3. cbn [str_res_pc str_res_st].
    split; [eapply msteps_trans; [exact Hms3 | exact Hms4]|]. split; [exact HDI3|]. split; [exact HRG4|].
    split; [exact I|]. intros r0 Hr. frx Hfr4. frx Hfr3. reflexivity.
Qed.

(* ===== NAME_STATE whole, from its body +0x9b8 ===== *)

(** NAME_STATE against [gzx_name]: COMMENT's body +0xb2c or, with output still pending after a flush, +0xdf8 *)
Lemma name_blkp : forall regs m1 m X G E N C h,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> ds_gzhead X = G -> Defl6x_1p.gzx_cells m1 G E N C h ->
  gzx_apart G E N C h -> SI X (ds_pending X) -> PBL < 2 ^ 31 -> 0 < PB ->
  (forall l, gzh_name h = Some l -> 0 <= ds_gzindex X <= Z.of_nat (Defl6x_1p.nul_len l)) ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x968)) : word) m s6p_rom)
                       (mkst R (ret_pc (snd (gzx_name h X)) ((waddr! (AddrP.f_deflate + 0xad4)) : word)) M s6p_rom)
    /\ DI m1 M (fst (gzx_name h X)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6x_2np.FXG.Walk.HREGS R
    /\ (snd (gzx_name h X) = false ->
        SI (fst (gzx_name h X)) (ds_pending (fst (gzx_name h X))) /\ ds_gzhead (fst (gzx_name h X)) = G
        /\ ds_gzindex (fst (gzx_name h X)) = match gzh_name h with Some _ => 0 | None => ds_gzindex X end
        /\ getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r NM_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m X G E N C h HDI HRG P10 EG GC GA HSI HPL UPB Hgz.
  pose proof HSI as (HX & Hb & Hp & Hpbs & Had & Hby & Hlen).
  destruct (nm_entryp regs m1 m X G E N C h HDI HRG EG GC GA ltac:(lia)) as (R1 & M1 & Hms1 & HRG1 & Hno & Hso & Hfr1).
  assert (A10 : getr R1 10 = zw strm) by (rewrite (Hfr1 10%bv eq_refl); exact P10).
  unfold gzx_name, nm_entry_pc in *. destruct (gzh_name h) as [l|] eqn:EN.
  2: { exists R1, M1. cbn [fst snd ret_pc]. split; [exact Hms1|]. split; [exact (Hno eq_refl)|]. split; [exact HRG1|].
       split; [intros _; split; [eapply SI_s; exact HSI|]; split; [dsred; exact EG|]; split; [dsred; reflexivity | exact A10]|].
       intros r0 Hr. frx Hfr1. reflexivity. }
  destruct (Hso ltac:(discriminate)) as (EM & P12). subst M1.
  pose proof (Hgz l eq_refl) as Hgz0. pose proof (nul_len_le l) as Hnl.
  destruct (nm_loopp (Datatypes.S (length l)) R1 m1 m X (ds_pending X) G E N C h l HDI HRG1 P12 A10 EG GC GA EN HSI HPL UPB
              Hgz0 ltac:(lia)) as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hpost & Hfr2).
  destruct (str_loopm (Datatypes.S (length l)) h l X (ds_pending X)) as [[s1 beg1]|x] eqn:Er.
  2: { exists R2, M2. cbn [fst snd ret_pc str_res_pc str_res_st] in Hms2, HDI2 |- *.
       split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|].
       split; [exact HRG2|]. split; [intros Hc; discriminate Hc|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
  destruct Hpost as (Q12 & Q10 & SI1 & EG1).
  pose proof SI1 as (HY1 & Hb1 & Hp1 & Hpbs1 & Had1 & Hby1 & Hlen1).
  cbn [fst snd ret_pc str_res_pc str_res_st] in Hms2, HDI2 |- *.
  destruct (nm_endp R2 m1 M2 s1 beg1 G E N C h HDI2 HRG2 Q12 Q10 EG1 GC GA Hb1 ltac:(lia) Had1)
    as (R3 & M3 & Hms3 & HRG3 & Hnc & Hc & Hfr3).
  unfold nm_end_pc, hcrc_update in *.
  destruct (negb (gzh_hcrc h =? 0) && (beg1 <? ds_pending s1)) eqn:Ec.
  - destruct (Hc eq_refl) as (EM & C1 & C10 & C11 & C12). subst M3.
    apply andb_prop in Ec as (_ & Ec2). apply Z.ltb_lt in Ec2.
    destruct (call_crc_pbop R3 m1 M2 s1 beg1 _ HDI2 HRG3 C1 ltac:(apply ret_ok_even; reflexivity) UPB C10 C11 C12
                ltac:(lia) ltac:(lia) Had1 Hby1)
      as (R4 & M4 & Hms4 & HDI4 & HRG4 & D10 & Hfr4 & Rcr).
    destruct (nm_end2p R4 m1 M4 s1 _ HDI4 HRG4 D10 ltac:(lia)) as (R5 & M5 & Hms5 & HDI5 & HRG5 & E10 & Hfr5).
    assert (Ecp : set_strm s1 (cset_adler (ds_strm s1) (cs_adler (ds_strm (crc_pending s1 beg1)))) = crc_pending s1 beg1).
    { unfold crc_pending. dsred. destruct (ds_strm s1). reflexivity. }
    rewrite Ecp in HDI5.
    assert (SIc : SI (crc_pending s1 beg1) beg1) by (rewrite <- Ecp; apply SI_adler; [exact SI1 | lia]).
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
            eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|].
    split; [intros _; split; [eapply SI_sg; exact SIc|]; split; [unfold crc_pending; dsred; exact EG1|];
            split; [dsred; reflexivity | exact E10]|].
    intros r0 Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - destruct (Hnc eq_refl) as (HDI3 & F10). exists R3, M3.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI3|]. split; [exact HRG3|].
    split; [intros _; split; [eapply SI_sg; exact SI1|]; split; [dsred; exact EG1|]; split; [dsred; reflexivity | exact F10]|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

End Walk.
End FXG.
