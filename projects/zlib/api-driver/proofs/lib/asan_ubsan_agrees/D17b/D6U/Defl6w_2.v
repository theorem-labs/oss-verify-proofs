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
  intros regs m1 m X HDI HRG Hwr Hwb Hstr Hlv Hss. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6u_wrap C48. rewrite Hwr in C48. sc_cell Hsc ds6u_w_bits C84.
  sc_cell Hsc ds6u_strategy C200. sc_cell Hsc ds6u_level C196. sc_cell Hsc ds6u_strstart C172.
  destruct (Z.leb_spec 2 (ds_strategy X)) as [S2|S2].
  - (* strategy >= 2: level flags 0, the level is not read *)
    rewrite (zhdr_mhdr0 X Hwb ltac:(lia) ltac:(flc)).
    run 60%nat [false; true] [RVal (ELit 1); RVal (EVar 37); RVal (EVar 36); RVal (EVar 38)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [ds_strategy X; ds_w_bits X; ds_strstart X].
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr|]. split; [x11 HR|]. split; [reg1 HR Hfr|]. fr_weak Hfr.
  - destruct (Z.ltb_spec (ds_level X) 2) as [L2|L2].
    + rewrite (zhdr_mhdr0 X Hwb ltac:(lia) ltac:(flc)).
      run 60%nat [false; false; false] [RVal (ELit 1); RVal (EVar 38); RVal (EVar 36); RVal (EVar 37); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31)] [ds_strategy X; ds_level X; ds_w_bits X; ds_strstart X].
      ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr|]. split; [x11 HR|]. split; [reg1 HR Hfr|]. fr_weak Hfr.
    + destruct (Z.ltb_spec (ds_level X) 6) as [L6|L6].
      * rewrite (zhdr_mhdrf X 64 Hwb ltac:(lia) ltac:(flc) ltac:(flc)).
        run 60%nat [false; false; true; false] [RVal (ELit 1); RVal (EVar 38); RVal (EVar 36); RVal (EVar 37); RVal (EVar 39)]
          [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31)] [ds_strategy X; ds_level X; ds_w_bits X; ds_strstart X].
        ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr|]. split; [x11 HR|]. split; [reg1 HR Hfr|]. fr_weak Hfr.
      * destruct (Z.eqb_spec (ds_level X) 6) as [E6|E6].
        -- rewrite (zhdr_mhdrf X 128 Hwb ltac:(lia) ltac:(flc) ltac:(flc)).
           run 60%nat [false; false; true; true; true] [RVal (ELit 1); RVal (EVar 38); RVal (EVar 36); RVal (EVar 37); RVal (EVar 39)]
             [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31)] [ds_strategy X; ds_level X; ds_w_bits X; ds_strstart X].
           ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr|]. split; [x11 HR|]. split; [reg1 HR Hfr|]. fr_weak Hfr.
        -- rewrite (zhdr_mhdrf X 192 Hwb ltac:(lia) ltac:(flc) ltac:(flc)).
           run 60%nat [false; false; true; true; false] [RVal (ELit 1); RVal (EVar 38); RVal (EVar 36); RVal (EVar 37); RVal (EVar 39)]
             [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31)] [ds_strategy X; ds_level X; ds_w_bits X; ds_strstart X].
           ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr|]. split; [x11 HR|]. split; [reg1 HR Hfr|]. fr_weak Hfr.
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
