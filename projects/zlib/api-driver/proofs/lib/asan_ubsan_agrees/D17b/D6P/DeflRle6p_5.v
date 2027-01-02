(*            (P deflate_rle,           ): deflate_rle on the dsl PLAIN image (D6P), the composition; the P twin of
            's D6U/DeflRle6u_5, in the shape of DeflHuff6p_3. The flush-block arms (the loop's FLUSH_BLOCK(s, 0) and the
   tail's FLUSH_BLOCK(s, 1) / (s, 0), each with flush_pending inlined:        's fp_seq on the DKH kit), the dispatch
   after the fill (the literal, or the scan then the match or the literal) against [r_rest], one loop iteration against
   [r_body], the loop by fuel, the tail (deflate_huff's: insert := 0, the last flush), and the top theorem
   [deflate_rle_run6p_ok] (the lz contract at frame DRLE_FRAME6p under [rle_safe6p]). Callees through DeflCall6p
   (call_fb / call_fw) and DeflKit6p (call_bits / call_mc / fp_finish). *)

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
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import DeflSlow6_1p DeflSlow6_2p DeflSlow6_3p DeflSlow6_5p DeflSlow6_6p DeflSlow6_Mp.
(* the generic (K, FR) kit last: its region / DI lemmas shadow DeflSlow6_1p's slow-frame ones of the same names *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p
  Lmatch6_runp FillWin6Ap FillWin6Dp DeflBlkApi6p DeflKit6p DeflCall6p DeflHuff6p_M DeflHuff6p_3
  DeflRle6p_M DeflRle6p_1 DeflRle6p_2 DeflRle6p_3 DeflRle6p_4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require DeflSlow6_9p DeflSlow6_11p.   (* image-free wrap / pending facts of the flush steps and of fill_window (zlib 1.4, as D6P/DeflHuff6p_3) *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* deflate_rle's frame fits the shared call kit (DeflCall6p: FR + 208 <= K). *)
Lemma rle_kf : DRLE_FR6p + 208 <= DRLE_FRAME6p.
Proof using . unfold DRLE_FR6p, DRLE_FRAME6p. lia. Qed.
Lemma rle_fr0 : 0 < DRLE_FR6p.
Proof using . unfold DRLE_FR6p. lia. Qed.

(* ------------------------------------------------------------------ *)
(* The scan's model facts                                              *)
(* ------------------------------------------------------------------ *)

Lemma rle_cmpk_bnd : forall n w prev scan sc ok, (0 < n)%nat -> rle_cmpk n w prev scan = (sc, ok) ->
  scan + 1 <= sc <= scan + Z.of_nat n.
Proof using .
  induction n as [|n IH]; intros w prev scan sc ok Hn H; [lia|]. cbn [rle_cmpk] in H.
  destruct (Z.eqb prev (arr_get w (scan + 1))).
  - destruct n as [|n].
    + cbn [rle_cmpk] in H. injection H as <- _. lia.
    + pose proof (IH w prev (scan + 1) sc ok ltac:(lia) H) as B. lia.
  - injection H as <- _. lia.
Qed.

(* the scan from turn k ends at least one byte on and never past strend *)
Lemma rle_loop_bnd : forall (n : nat) k w prev str, k = 32 - Z.of_nat n -> 0 <= k < 32 ->
  str + 3 + 8 * k <= rle_cmp_loop (S n) w prev (str + 2 + 8 * k) (str + 258) <= str + 258.
Proof using .
  induction n as [|n IH]; intros k w prev str Ek Hk; [lia|].
  rewrite DeflRle6p_2.rle_cmp_loop_S.
  destruct (rle_cmpk 8 w prev (str + 2 + 8 * k)) as [sc ok] eqn:E.
  pose proof (rle_cmpk_bnd 8 w prev _ sc ok ltac:(lia) E) as B. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in B.
  destruct (ok && (sc <? str + 258))%bool eqn:C.
  - apply andb_prop in C. destruct C as [-> Clt]. apply Z.ltb_lt in Clt.
    pose proof (DeflRle6p_2.rle_cmpk_ok 8 _ _ _ _ E) as Esc. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Esc.
    replace sc with (str + 2 + 8 * (k + 1)) by lia.
    pose proof (IH (k + 1) w prev str ltac:(lia) ltac:(lia)) as B2. lia.
  - destruct ok.
    + pose proof (DeflRle6p_2.rle_cmpk_ok 8 _ _ _ _ E) as Esc. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Esc. lia.
    + lia.
Qed.

(* when the first three bytes match, r_ml is the scan's run capped by lookahead *)
Lemma r_ml_eq : forall X0, 3 <= ds_lookahead X0 -> 0 < ds_strstart X0 -> r_ok3 X0 = true ->
  r_ml X0 = (let sc := rle_cmp_loop 33 (ds_window X0) (arr_get (ds_window X0) (ds_strstart X0 - 1))
                                    (ds_strstart X0 + 2 + 8 * 0) (ds_strstart X0 + MAX_MATCH) in
             if ds_lookahead X0 <? sc - ds_strstart X0 then ds_lookahead X0 else sc - ds_strstart X0).
Proof using .
  intros X0 Hl Hs Hok. unfold r_ml. rewrite Hok.
  replace (MIN_MATCH <=? ds_lookahead X0) with true by (symmetry; apply Z.leb_le; unfold MIN_MATCH; lia).
  replace (0 <? ds_strstart X0) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb].
  unfold r_ok3 in Hok. unfold r_scanv. cbv zeta.
  destruct (rle_cmpk 3 (ds_window X0) (arr_get (ds_window X0) (ds_strstart X0 - 1)) (ds_strstart X0 - 1)) as [sc3 ok3] eqn:E3.
  cbn [fst snd] in Hok |- *. subst ok3.
  pose proof (DeflRle6p_2.rle_cmpk_ok 3 _ _ _ _ E3) as Esc. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Esc.
  replace sc3 with (ds_strstart X0 + 2 + 8 * 0) by lia.
  set (L := rle_cmp_loop 33 _ _ _ _).
  replace (MAX_MATCH - (ds_strstart X0 + MAX_MATCH - L)) with (L - ds_strstart X0) by lia. reflexivity.
Qed.

(* r_rest in the two shapes the code takes: the literal with match_length 0, and the match of length v *)
Lemma r_rest_lit0 : forall X1, r_ml (set_match_length X1 0) = 0 ->
  r_rest X1 = r_bf (rlit_st (set_match_length X1 0))
                   (ds_sym_next (set_match_length X1 0) + 3 =? ds_sym_end (set_match_length X1 0)).
Proof using .
  intros X1 H. unfold r_rest, r_scan_st. cbv zeta. rewrite H.
  replace (set_match_length (set_match_length X1 0) 0) with (set_match_length X1 0) by reflexivity.
  replace (MIN_MATCH <=? ds_match_length (set_match_length X1 0)) with false by reflexivity. reflexivity.
Qed.

Lemma r_rest_dist : forall X1 v, r_ml (set_match_length X1 0) = v -> MIN_MATCH <= v ->
  r_rest X1 = r_bf (rdist_st (set_match_length (set_match_length X1 0) v))
                   (ds_sym_next (set_match_length (set_match_length X1 0) v) + 3
                    =? ds_sym_end (set_match_length (set_match_length X1 0) v)).
Proof using .
  intros X1 v H Hm. unfold r_rest, r_scan_st. cbv zeta. rewrite H.
  replace (MIN_MATCH <=? ds_match_length (set_match_length (set_match_length X1 0) v)) with true
    by (symmetry; apply Z.leb_le; exact Hm).
  reflexivity.
Qed.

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
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DRLE_FRAME6p DRLE_FR6p.
Hypothesis MEMCPY : memcpy_run6p.
Hypothesis MEMSET : memset_run6p.
Hypothesis ADLER : adler32_run6p ROM.
Hypothesis TFBITS : tr_flush_bits_run6p.
Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
Hypothesis TFB : tr_flush_block_run6p FBSAFE.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DRLE_FRAME6p DRLE_FR6p).

Let HL : ZRH6p DRLE_FRAME6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_1.HREGS S flush sp).
Local Abbreviation HREGS_via3 := (DeflRle6p_1.HREGS_via S flush sp).
Local Abbreviation TREGS := (DeflRle6p_1.TREGS S sp).
Local Abbreviation LOC := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_1.LOC S sp).
Local Abbreviation LOC_DI := (DeflRle6p_1.LOC_DI ROM mem S p zp ds flush ra sp HH).
Local Abbreviation FPR := (DeflSlow6_6p.FPR S p).
Local Abbreviation head_blk := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_1.head_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fillr_blk := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_1.fillr_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation nofill_blk := (DeflRle6p_1.nofill_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation scan3_blk := (DeflRle6p_1.scan3_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation scan_loop := (DeflRle6p_2.scan_loop ROM mem S p zp ds flush ra sp HH).
Local Abbreviation lit0_blk := (DeflRle6p_3.lit0_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation lit_blk := (DeflRle6p_3.lit_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation mdist_blk := (DeflRle6p_3.mdist_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fba_blk := (DeflRle6p_3.fba_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fbb_blk := (DeflRle6p_3.fbb_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fbc_blk := (DeflRle6p_3.fbc_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fbd_blk := (DeflRle6p_3.fbd_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fbe_blk := (DeflRle6p_3.fbe_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation brk0_blk := (DeflRle6p_4.brk0_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation brk_blk := (DeflRle6p_4.brk_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fina_blk := (DeflRle6p_4.fina_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fin4e_blk := (DeflRle6p_4.fin4e_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fin0e_blk := (DeflRle6p_4.fin0e_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fbbT_blk := (DeflRle6p_4.fbbT_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fbcT_blk := (DeflRle6p_4.fbcT_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fbdT_blk := (DeflRle6p_4.fbdT_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_4.FRM sp).
Local Abbreviation FRM_keep := (DeflRle6p_4.FRM_keep ROM mem S p zp ds flush ra sp HH).
Local Abbreviation pro_blk := (DeflRle6p_4.pro_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation epi_blk := (DeflRle6p_4.epi_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation call_fb := (DeflCall6p.call_fb ROM mem S p zp ds flush ra sp DRLE_FRAME6p DRLE_FR6p FBSAFE MEMCPY MEMSET TFB HH rle_kf rle_fr0).
Local Abbreviation call_fw := (DeflCall6p.call_fw ROM mem S p zp ds flush ra sp DRLE_FRAME6p DRLE_FR6p MEMCPY MEMSET ADLER HH rle_kf rle_fr0).
Local Abbreviation flush_ok := (flush_ok6p FBSAFE).
Local Abbreviation fb_bufp := (DeflSlow6_6p.fb_bufp p).
Local Abbreviation fb_len := DeflSlow6_6p.fb_len.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac hregs_via HRG Hfr := apply (HREGS_via3 _ _ _ HRG Hfr); reflexivity.
Local Ltac tregs_via HRG Hfr := apply (DeflRle6p_1.TREGS_via S sp _ _ _ HRG Hfr); reflexivity.

(* ------------------------------------------------------------------ *)
(* The caller's registers deflate_rle never touches (it saves and restores every s register): gp, tp *)
(* ------------------------------------------------------------------ *)

Definition KEEP (regs0 R : bvmap 5 word) : Prop := getr R 3 = getr regs0 3 /\ getr R 4 = getr regs0 4.

Lemma KEEP_via : forall regs0 R R' L,
  KEEP regs0 R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  reg_in 3%bv L = false -> reg_in 4%bv L = false -> KEEP regs0 R'.
Proof using .
  intros regs0 R R' L (A3 & A4) Hfr E3 E4. unfold KEEP. rewrite (Hfr _ E3), (Hfr _ E4). split; assumption.
Qed.

Local Ltac keep_via HK Hfr := apply (KEEP_via _ _ _ _ HK Hfr); reflexivity.
Local Ltac retok := apply ret_ok_even; reflexivity.

Lemma avail_bound : forall m1 m X, DI m1 m X -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32.
Proof using HWF.
  intros m1 m X (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Eout & Hao & Hol)) & _).
  pose proof (wf_ao _ HWF). lia.
Qed.

Lemma di_sizes : forall m1 m X, DI m1 m X -> ds_w_size X = ws /\ ds_hash_size X = hs /\ ds_lit_bufsize X = lbs.
Proof using . intros m1 m X (_ & _ & HS3). exact HS3. Qed.

Lemma HREGS_fbc : forall R R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS R -> (forall r : reg, reg_in r TFB_CLOB = false -> getr R' r = getr R r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS R'.
Proof using . intros R R' H Hfr. hregs_via H Hfr. Qed.
Lemma HREGS_fw : forall R R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS R -> (forall r : reg, reg_in r c_clob = false -> getr R' r = getr R r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS R'.
Proof using . intros R R' H Hfr. hregs_via H Hfr. Qed.

(* ------------------------------------------------------------------ *)
(* _tr_flush_block at any of the three call sites                      *)
(* ------------------------------------------------------------------ *)

Lemma call_fb_at : forall regs0 regs m1 m X (ra' : word) last,
  DI m1 m X -> KEEP regs0 regs -> ret_ok ra' -> flush_ok X last -> 0 <= last <= 1 ->
  getr regs 10 = zw S -> getr regs 11 = zw (fb_bufp X) -> getr regs 12 = zw (fb_len X) ->
  getr regs 13 = zw last -> getr regs 2 = zw SP -> getr regs 1 = ra' ->
  let buf := if 0 <=? ds_block_start X then Some (wrap32 (ds_block_start X)) else None in
  let len := wrap64 (ds_strstart X - ds_block_start X) in
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f__tr_flush_block) : word) m s6p_rom) (mkst R ra' m' s6p_rom)
    /\ DI m1 m' (tr_flush_block X buf len last)
    /\ KEEP regs0 R
    /\ (forall r : reg, reg_in r TFB_CLOB = false -> getr R r = getr regs r).
Proof using HWF MEMCPY MEMSET TFB.
  intros regs0 regs m1 m X ra' last HDI HK Hret HFO Hlast A10 A11 A12 A13 A2 A1 buf len.
  pose proof (di_sizes _ _ _ HDI) as (Ews & Ehs & Elbs). pose proof (wf_wsz _ HWF) as Wws.
  unfold flush_ok6p in HFO. rewrite Elbs, Ews in HFO. fold buf len in HFO.
  destruct HFO as (Hsafe & HBI & Hsb & Hbs & Hstr & Hs31 & Hwb & _).
  assert (Elen : len = ds_strstart X - ds_block_start X) by (subst len; rewrite wrap64_mod; apply Z.mod_small; lia).
  assert (Hbuf : match buf with
                 | None => fb_bufp X = 0
                 | Some off => fb_bufp X = W + off /\ 0 <= off < 2 ^ 32 /\ (len <> 0 -> off + len <= 2 * ws)
                 end).
  { subst buf. unfold DeflSlow6_6p.fb_bufp. destruct (Z.leb_spec 0 (ds_block_start X)).
    - replace (ds_block_start X <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      rewrite wrap32_mod, Z.mod_small by lia. split; [reflexivity|]. split; [lia|]. intros _. lia.
    - replace (ds_block_start X <? 0) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
  unfold DeflSlow6_6p.fb_len in A12. fold len in A12.
  destruct (call_fb regs m1 m X ra' buf (fb_bufp X) len last
              HDI Hret Hsafe HBI Hlast ltac:(lia) Hwb Hbuf A10 A11 A12 A13 A2 A1)
    as (R2 & m2 & Hms2 & HDI2 & CE2 & Hfr2).
  exists R2, m2. split; [exact Hms2|]. split; [exact HDI2|]. split; [keep_via HK Hfr2 | exact Hfr2].
Qed.

(* ------------------------------------------------------------------ *)
(* block_start := strstart, then the inlined flush_pending (       's D6P/DeflSlow6_9p fp_seq, on the DKH kit) *)
(* ------------------------------------------------------------------ *)

Section FPSeq.
  Variables (RP : bvmap 5 word -> Prop) (rs rS rl1 rl2 : reg) (PCB PCC PCD PCE : word) (regs0 : bvmap 5 word).
  Hypothesis RP_fb : forall R R', RP R -> (forall r : reg, reg_in r FB_CLOB = false -> getr R' r = getr R r) -> RP R'.
  Hypothesis RP_mc : forall R R', RP R -> (forall r : reg, reg_in r memcpy_clob = false -> getr R' r = getr R r) -> RP R'.
  Hypothesis Hrs1 : reg_in rs FB_CLOB = false.
  Hypothesis Hrs2 : reg_in rs memcpy_clob = false.
  Hypothesis HrS1 : reg_in rS FB_CLOB = false.
  Hypothesis HrS2 : reg_in rS memcpy_clob = false.
  Hypothesis Hrl1 : reg_in rl1 memcpy_clob = false.
  Hypothesis Hrl2 : reg_in rl2 memcpy_clob = false.
  Hypothesis B_blk : forall regs m1 m X,
    DI m1 m X -> RP regs -> KEEP regs0 regs -> 0 <= ds_strstart X <= 2 * ws ->
    exists R M,
      msteps DPImg.psegs (mkst regs PCB m s6p_rom) (mkst R ((waddr! AddrP.f__tr_flush_bits) : word) M s6p_rom)
      /\ DI m1 M (set_block_start X (ds_strstart X))
      /\ RP R /\ KEEP regs0 R /\ FPR rs rS R /\ getr R 10 = zw S /\ getr R 1 = PCC.
  Hypothesis C_blk : forall regs m1 m X,
    DI m1 m X -> RP regs -> KEEP regs0 regs -> FPR rs rS regs ->
    0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= ds_pending_out X <= PBL ->
    exists R,
      msteps DPImg.psegs (mkst regs PCC m s6p_rom) (mkst R (DeflSlow6_6p.fpa_pc X PCE ((waddr! AddrP.f_memcpy) : word)) m s6p_rom)
      /\ RP R /\ KEEP regs0 R /\ FPR rs rS R
      /\ (fp_len X <> 0 ->
          getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
          /\ getr R 12 = zw (fp_len X) /\ getr R rl1 = zw (fp_len X) /\ getr R rl2 = zw (fp_len X) /\ getr R 1 = PCD).
  Hypothesis D_blk : forall regs m1 M0 X len,
    DI m1 M0 X -> RP regs -> KEEP regs0 regs -> FPR rs rS regs -> getr regs rl1 = zw len -> getr regs rl2 = zw len ->
    0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
    0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
    exists R,
      msteps DPImg.psegs (mkst regs PCD M0 s6p_rom) (mkst R PCE (DeflSlow6_6p.fp_tower S p zp M0 X len) s6p_rom)
      /\ RP R /\ KEEP regs0 R.
  Hypothesis PCC_ok : ret_ok PCC.
  Hypothesis PCD_ok : ret_ok PCD.

  Lemma fp_seq : forall regs m1 m X8,
    DI m1 m X8 -> RP regs -> KEEP regs0 regs ->
    0 <= ds_strstart X8 <= 2 * ws ->
    (let X9 := set_block_start X8 (ds_strstart X8) in
     BINV PBL X9 /\ ds_pending (tr_flush_bits X9) <= PBL
     /\ let X10 := tr_flush_bits X9 in
        0 <= ds_pending X10 < 2 ^ 31 /\ 0 <= ds_pending_out X10 /\ ds_pending_out X10 + fp_len X10 <= PBL
        /\ 0 <= cs_total_out (ds_strm X10) < 2 ^ 64) ->
    exists R M,
      msteps DPImg.psegs (mkst regs PCB m s6p_rom) (mkst R PCE M s6p_rom)
      /\ DI m1 M (let X10 := tr_flush_bits (set_block_start X8 (ds_strstart X8)) in
                  if fp_len X10 =? 0 then X10 else fp_tail X10 (fp_len X10))
      /\ RP R /\ KEEP regs0 R.
  Proof using B_blk C_blk D_blk HWF HrS1 HrS2 Hrl1 Hrl2 Hrs1 Hrs2 MEMCPY PCC_ok PCD_ok RP_fb RP_mc TFBITS.
    intros regs m1 m X8 HDI8 HRG2 HK2 Hstr8 (HBI9 & Hroom & Hp10 & Hpo10 & Hpl10 & Htot10).
    pose proof (wf_lbs _ HWF) as Wlbs.
    destruct (B_blk regs m1 m X8 HDI8 HRG2 HK2 Hstr8) as (R3 & m3 & Hms3 & HDI3 & HRG3 & HK3 & F3 & B10 & B1).
    destruct (DeflKit6p.call_bits _ _ _ _ _ _ _ _ _ _ _ TFBITS HH R3 m1 m3 (set_block_start X8 (ds_strstart X8)) PCC HDI3 PCC_ok HBI9 Hroom B10 B1)
      as (R4 & m4 & Hms4 & HDI4 & Hfr4 & _).
    assert (HK4 : KEEP regs0 R4) by (keep_via HK3 Hfr4).
    revert Hroom Hp10 Hpo10 Hpl10 Htot10 HDI4. generalize (tr_flush_bits (set_block_start X8 (ds_strstart X8))).
    intros X10 Hroom Hp10 Hpo10 Hpl10 Htot10 HDI4.
    assert (HRG4 : RP R4) by (exact (RP_fb _ _ HRG3 Hfr4)).
    assert (F4 : FPR rs rS R4).
    { destruct F3 as [F3a F3b]. split; [rewrite (Hfr4 rs Hrs1); exact F3a | rewrite (Hfr4 rS HrS1); exact F3b]. }
    pose proof (avail_bound _ _ _ HDI4) as Hav10.
    destruct (DeflSlow6_6p.fp_len_eq X10 ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
    destruct (C_blk R4 m1 m4 X10 HDI4 HRG4 HK4 F4 Hp10 Hav10 ltac:(lia)) as (R5 & Hms5 & HRG5 & HK5 & F5 & Hcopy).
    assert (MID : exists R6p m6,
              msteps DPImg.psegs (mkst R5 (DeflSlow6_6p.fpa_pc X10 PCE ((waddr! AddrP.f_memcpy) : word)) m4 s6p_rom) (mkst R6p PCE m6 s6p_rom)
              /\ DI m1 m6 (if fp_len X10 =? 0 then X10 else fp_tail X10 (fp_len X10))
              /\ RP R6p /\ KEEP regs0 R6p).
    { unfold DeflSlow6_6p.fpa_pc. destruct (Z.eqb_spec (fp_len X10) 0) as [Hz|Hnz].
      - exists R5, m4. split; [apply mst_refl|]. split; [exact HDI4|]. split; [exact HRG5 | exact HK5].
      - destruct (Hcopy Hnz) as (C10 & C11 & C12 & C20 & C9 & C1).
        set (n := Z.to_nat (fp_len X10)).
        assert (En : Z.of_nat n = fp_len X10) by (subst n; lia).
        rewrite <- En in C12.
        destruct (DeflKit6p.call_mc _ _ _ _ _ _ _ _ _ _ _ MEMCPY HH R5 m1 m4 X10 n PCD HDI4 PCD_ok Hpo10 ltac:(rewrite En; lia) ltac:(rewrite En; lia)
                    C1 C10 C11 C12)
          as (R6p & Hms6 & D10 & Hfr6).
        assert (HK6 : KEEP regs0 R6p) by (keep_via HK5 Hfr6).
        set (M0 := wbytes m4 (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X10))))) (fbytes (arr_get (ds_pending_buf X10)) (ds_pending_out X10) n)) in *.
        assert (HDI6 : DI M0 M0 X10).
        { subst M0. apply (DeflKit6p.DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH m1); [exact HDI4|]. rewrite fbytes_length, En. lia. }
        assert (HRG6 : RP R6p) by (exact (RP_mc _ _ HRG5 Hfr6)).
        assert (F6 : FPR rs rS R6p).
        { destruct F5 as [Fa Fb]. split; [rewrite (Hfr6 rs Hrs2); exact Fa | rewrite (Hfr6 rS HrS2); exact Fb]. }
        assert (C20' : getr R6p rl1 = zw (fp_len X10)) by (rewrite (Hfr6 rl1 Hrl1); exact C20).
        assert (C9' : getr R6p rl2 = zw (fp_len X10)) by (rewrite (Hfr6 rl2 Hrl2); exact C9).
        destruct (D_blk R6p M0 M0 X10 (fp_len X10) HDI6 HRG6 HK6 F6 C20' C9' ltac:(lia) ltac:(lia) ltac:(lia) Hpo10 ltac:(lia) Htot10)
          as (R7 & Hms7 & HRG7 & HK7).
        exists R7, (DeflSlow6_6p.fp_tower S p zp M0 X10 (fp_len X10)).
        split; [eapply msteps_trans; [exact Hms6 | exact Hms7]|].
        split.
        { pose proof (DeflKit6p.fp_finish _ _ _ _ _ _ _ _ _ _ _ HH m1 m4 X10 n (cs_total_out (ds_strm X10) + fp_len X10) HDI4) as FF.
          cbv zeta in FF. rewrite En in FF. unfold DeflSlow6_6p.fp_tower. subst M0.
          apply FF; lia. }
        split; [exact HRG7 | exact HK7]. }
    destruct MID as (R6p & m6 & Hms6 & HDI6 & HRG6 & HK6).
    exists R6p, m6. split; [| split; [exact HDI6 | split; [exact HRG6 | exact HK6]]].
    eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4|]. eapply msteps_trans; [exact Hms5 | exact Hms6].
  Qed.
End FPSeq.

Lemma HREGS_fb : forall R R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS R -> (forall r : reg, reg_in r FB_CLOB = false -> getr R' r = getr R r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS R'.
Proof using . intros R R' H Hfr. hregs_via H Hfr. Qed.
Lemma HREGS_mc : forall R R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS R -> (forall r : reg, reg_in r memcpy_clob = false -> getr R' r = getr R r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS R'.
Proof using . intros R R' H Hfr. hregs_via H Hfr. Qed.
Lemma TREGS_fb : forall R R', TREGS R -> (forall r : reg, reg_in r FB_CLOB = false -> getr R' r = getr R r) -> TREGS R'.
Proof using . intros R R' H Hfr. tregs_via H Hfr. Qed.
Lemma TREGS_mc : forall R R', TREGS R -> (forall r : reg, reg_in r memcpy_clob = false -> getr R' r = getr R r) -> TREGS R'.
Proof using . intros R R' H Hfr. tregs_via H Hfr. Qed.

(* the loop's site: strm in s10, the state in s2, the length in s3 (zlib 1.4; 1.3.1: strm in s9, the length in s3 / s10) *)
Lemma fp_seqL : forall regs0 regs m1 m X8,
  DI m1 m X8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS regs -> KEEP regs0 regs ->
  0 <= ds_strstart X8 <= 2 * ws ->
  (let X9 := set_block_start X8 (ds_strstart X8) in
   BINV PBL X9 /\ ds_pending (tr_flush_bits X9) <= PBL
   /\ let X10 := tr_flush_bits X9 in
      0 <= ds_pending X10 < 2 ^ 31 /\ 0 <= ds_pending_out X10 /\ ds_pending_out X10 + fp_len X10 <= PBL
      /\ 0 <= cs_total_out (ds_strm X10) < 2 ^ 64) ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_rle + 0x230)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_rle + 0x84)) : word) M s6p_rom)
    /\ DI m1 M (let X10 := tr_flush_bits (set_block_start X8 (ds_strstart X8)) in
                if fp_len X10 =? 0 then X10 else fp_tail X10 (fp_len X10))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS R /\ KEEP regs0 R.
Proof using HWF MEMCPY TFBITS.
  intros regs0.
  apply (fp_seq (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_1.HREGS S flush sp) 26%bv 18%bv 19%bv 19%bv ((waddr! (AddrP.f_deflate_rle + 0x230)) : word) ((waddr! (AddrP.f_deflate_rle + 0x248)) : word) ((waddr! (AddrP.f_deflate_rle + 0x26c)) : word) ((waddr! (AddrP.f_deflate_rle + 0x84)) : word) regs0
           HREGS_fb HREGS_mc eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  - intros regs m1 m X HDI HRG HK Hstr.
    destruct (fbb_blk regs m1 m X HDI HRG Hstr) as (R & M & Hms & HDI' & HRG' & F & A10 & A1 & A2 & Hfr).
    exists R, M. split; [exact Hms|]. split; [exact HDI'|]. split; [exact HRG'|]. split; [keep_via HK Hfr|].
    split; [exact F|]. split; [exact A10 | exact A1].
  - intros regs m1 m X HDI HRG HK F Hp Hav Hpo.
    destruct (fbc_blk regs m1 m X HDI HRG F Hp Hav Hpo) as (R & Hms & HRG' & F' & Hc & Hfr).
    exists R. split; [exact Hms|]. split; [exact HRG'|]. split; [keep_via HK Hfr|]. split; [exact F'|].
    intros Hnz. destruct (Hc Hnz) as (C10 & C11 & C12 & C19 & C1 & C2). repeat split; assumption.
  - intros regs m1 M0 X len HDI HRG HK F Q19 Q19' Hlen Hpd Hav Hpo0 Hpo1 Htot.
    destruct (fbd_blk regs m1 M0 X len HDI HRG F Q19 Hlen Hpd Hav Hpo0 Hpo1 Htot) as (R & Hms & HRG' & F' & Hfr).
    exists R. split; [exact Hms|]. split; [exact HRG' | keep_via HK Hfr].
  - retok.
  - retok.
Qed.

(* the tail's two sites: strm in s3, the state in s1, the length in s2 (zlib 1.4; 1.3.1 also kept it in s4) *)
Lemma fp_seqT : forall (PCB PCC PCD PCE : word),
  (PCB = ((waddr! (AddrP.f_deflate_rle + 0x470)) : word) /\ PCC = ((waddr! (AddrP.f_deflate_rle + 0x488)) : word)
   /\ PCD = ((waddr! (AddrP.f_deflate_rle + 0x4ac)) : word) /\ PCE = ((waddr! (AddrP.f_deflate_rle + 0x4f4)) : word))
  \/ (PCB = ((waddr! (AddrP.f_deflate_rle + 0x538)) : word) /\ PCC = ((waddr! (AddrP.f_deflate_rle + 0x550)) : word)
      /\ PCD = ((waddr! (AddrP.f_deflate_rle + 0x574)) : word) /\ PCE = ((waddr! (AddrP.f_deflate_rle + 0x5bc)) : word)) ->
  forall regs0 regs m1 m X8,
  DI m1 m X8 -> TREGS regs -> KEEP regs0 regs ->
  0 <= ds_strstart X8 <= 2 * ws ->
  (let X9 := set_block_start X8 (ds_strstart X8) in
   BINV PBL X9 /\ ds_pending (tr_flush_bits X9) <= PBL
   /\ let X10 := tr_flush_bits X9 in
      0 <= ds_pending X10 < 2 ^ 31 /\ 0 <= ds_pending_out X10 /\ ds_pending_out X10 + fp_len X10 <= PBL
      /\ 0 <= cs_total_out (ds_strm X10) < 2 ^ 64) ->
  exists R M,
    msteps DPImg.psegs (mkst regs PCB m s6p_rom) (mkst R PCE M s6p_rom)
    /\ DI m1 M (let X10 := tr_flush_bits (set_block_start X8 (ds_strstart X8)) in
                if fp_len X10 =? 0 then X10 else fp_tail X10 (fp_len X10))
    /\ TREGS R /\ KEEP regs0 R.
Proof using HWF MEMCPY TFBITS.
  intros PCB PCC PCD PCE HP regs0.
  assert (HCok : ret_ok PCC) by (destruct HP as [(_ & -> & _)|(_ & -> & _)]; retok).
  assert (HDok : ret_ok PCD) by (destruct HP as [(_ & _ & -> & _)|(_ & _ & -> & _)]; retok).
  apply (fp_seq (DeflRle6p_1.TREGS S sp) 19%bv 9%bv 18%bv 18%bv PCB PCC PCD PCE regs0
           TREGS_fb TREGS_mc eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  - intros regs m1 m X HDI HRG HK Hstr.
    destruct (fbbT_blk PCB PCC regs m1 m X ltac:(destruct HP as [(-> & -> & _)|(-> & -> & _)]; [left | right]; split; reflexivity)
                HDI HRG Hstr) as (R & M & Hms & HDI' & HRG' & F & A10 & A1 & A2 & Hfr).
    exists R, M. split; [exact Hms|]. split; [exact HDI'|]. split; [exact HRG'|]. split; [keep_via HK Hfr|].
    split; [exact F|]. split; [exact A10 | exact A1].
  - intros regs m1 m X HDI HRG HK F Hp Hav Hpo.
    destruct (fbcT_blk PCC PCD PCE regs m1 m X
                ltac:(destruct HP as [(_ & -> & -> & ->)|(_ & -> & -> & ->)]; [left | right]; repeat split; reflexivity)
                HDI HRG F Hp Hav Hpo) as (R & Hms & HRG' & F' & Hc & Hfr).
    exists R. split; [exact Hms|]. split; [exact HRG'|]. split; [keep_via HK Hfr|]. split; [exact F'|].
    intros Hnz. destruct (Hc Hnz) as (C10 & C11 & C12 & C18 & C1 & C2). repeat split; assumption.
  - intros regs m1 M0 X len HDI HRG HK F Q18 Q18' Hlen Hpd Hav Hpo0 Hpo1 Htot.
    destruct (fbdT_blk PCD PCE regs m1 M0 X len
                ltac:(destruct HP as [(_ & _ & -> & ->)|(_ & _ & -> & ->)]; [left | right]; split; reflexivity)
                HDI HRG F Q18 Hlen Hpd Hav Hpo0 Hpo1 Htot) as (R & Hms & HRG' & F' & Hfr).
    exists R. split; [exact Hms|]. split; [exact HRG' | keep_via HK Hfr].
  - exact HCok.
  - exact HDok.
Qed.

(* ------------------------------------------------------------------ *)
(* The loop's FLUSH_BLOCK(s, 0): +0x1fc -> loop head, or return need_more *)
(* ------------------------------------------------------------------ *)

Lemma from_fb : forall regs0 regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS regs -> KEEP regs0 regs -> getr regs 10 = zw (ds_strstart X) ->
  flush_ok X 0 ->
  exists R M,
    DI m1 M (fst (flush_block X 0)) /\ KEEP regs0 R
    /\ match snd (flush_block X 0) with
       | Some bs => msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_rle + 0x1fc)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_rle + 0x5cc)) : word) M s6p_rom)
                    /\ getr R 10 = zw (bs_code bs) /\ getr R 2 = zw SP
       | None => msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_rle + 0x1fc)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_rle + 0x90)) : word) M s6p_rom)
                 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS R
       end.
Proof using HWF MEMCPY MEMSET TFB TFBITS.
  intros regs0 regs m1 m X HDI HRG HK Q10 HFO.
  pose proof (di_sizes _ _ _ HDI) as (Ews & Ehs & Elbs). pose proof (wf_wsz _ HWF) as Wws.
  pose proof HFO as HFO'. unfold flush_ok6p in HFO'. rewrite Elbs, Ews in HFO'.
  destruct HFO' as (_ & _ & Hsb & Hbs & Hstr & Hs31 & _ & Hstr8 & HREST).
  destruct (fba_blk regs m1 m X HDI HRG Q10 ltac:(lia) ltac:(lia)) as (R1 & Hms1 & HRG1 & A10 & A11 & A12 & A13 & A1 & A2 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  destruct (call_fb_at regs0 R1 m1 m X ((waddr! (AddrP.f_deflate_rle + 0x230)) : word) 0 HDI HK1 ltac:(retok) HFO ltac:(lia) A10 A11 A12 A13 A2 A1)
    as (R2 & m2 & Hms2 & HDI2 & HK2 & Hfr2).
  assert (HRG2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS R2) by exact (HREGS_fbc _ _ HRG1 Hfr2).
  rewrite flush_block_fst, flush_block_snd, flush_block_fst, flush_block_only_eq. cbv zeta.
  replace (negb (0 =? 0)) with false by reflexivity.
  revert Hstr8 HREST HDI2.
  generalize (tr_flush_block X (if 0 <=? ds_block_start X then Some (wrap32 (ds_block_start X)) else None) (wrap64 (ds_strstart X - ds_block_start X)) 0).
  intros X8 Hstr8 HREST HDI2.
  destruct (fp_seqL regs0 R2 m1 m2 X8 HDI2 HRG2 HK2 Hstr8 HREST)
    as (R6 & m6 & Hms6 & HDI6 & HRG6 & HK6).
  cbv zeta in HDI6. revert HDI6. generalize (tr_flush_bits (set_block_start X8 (ds_strstart X8))); intros X10.
  generalize (if fp_len X10 =? 0 then X10 else fp_tail X10 (fp_len X10)); intros X11 HDI6.
  pose proof (avail_bound _ _ _ HDI6) as Hav11.
  destruct (fbe_blk R6 m1 m6 X11 HDI6 HRG6 Hav11) as (R8 & Hms8 & HRG8 & Z10 & Hfr8).
  assert (HK8 : KEEP regs0 R8) by (keep_via HK6 Hfr8).
  exists R8, m6. split; [exact HDI6|]. split; [exact HK8|].
  unfold DeflSlow6_6p.avail_pc in Hms8.
  revert Hms8. destruct (Z.eqb_spec (cs_avail_out (ds_strm X11)) 0) as [Hz|Hnz]; intros Hms8.
  - cbn [bs_code]. split; [| split; [exact (Z10 Hz) | destruct HRG8 as (_ & W2 & _); exact W2]].
    eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms6 | exact Hms8].
  - split; [| exact HRG8].
    eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms6 | exact Hms8].
Qed.

(* ------------------------------------------------------------------ *)
(* The tail's FLUSH_BLOCK(s, 1) (Z_FINISH) and FLUSH_BLOCK(s, 0), from the _tr_flush_block call to +0x5cc *)
(* ------------------------------------------------------------------ *)

Lemma from_fbt : forall regs0 regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS regs -> KEEP regs0 regs ->
  getr regs 10 = zw S -> getr regs 11 = zw (fb_bufp X) -> getr regs 12 = zw (fb_len X) ->
  getr regs 13 = zw 1 -> getr regs 1 = ((waddr! (AddrP.f_deflate_rle + 0x470)) : word) ->
  flush_ok X 1 ->
  0 <= ds_wrap X < 2 ^ 31 ->
  exists R M,
    DI m1 M (fst (flush_block X 1)) /\ KEEP regs0 R
    /\ msteps DPImg.psegs (mkst regs ((waddr! AddrP.f__tr_flush_block) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_rle + 0x5cc)) : word) M s6p_rom)
    /\ getr R 10 = zw (match snd (flush_block X 1) with
                       | Some bs => if negb (ds_pending (fst (flush_block X 1)) =? 0) || negb (ds_wrap (fst (flush_block X 1)) =? 0) then bs_code bs else 3
                       | None => 3 end)
    /\ getr R 2 = zw SP.
Proof using HWF MEMCPY MEMSET TFB TFBITS.
  intros regs0 regs m1 m X HDI HRG HK A10 A11 A12 A13 A1 HFO.
  pose proof (di_sizes _ _ _ HDI) as (Ews & Ehs & Elbs). pose proof (wf_wsz _ HWF) as Wws.
  pose proof HFO as HFO'. unfold flush_ok6p in HFO'. rewrite Elbs, Ews in HFO'.
  destruct HFO' as (_ & _ & Hsb & Hbs & Hstr & Hs31 & _ & Hstr8 & HREST).
  pose proof HRG as (P8 & P2 & _).
  destruct (call_fb_at regs0 regs m1 m X ((waddr! (AddrP.f_deflate_rle + 0x470)) : word) 1 HDI HK ltac:(retok) HFO ltac:(lia) A10 A11 A12 A13 P2 A1)
    as (R2 & m2 & Hms2 & HDI2 & HK2 & Hfr2).
  assert (HRG2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS R2) by exact (HREGS_fbc _ _ HRG Hfr2).
  rewrite flush_block_fst, flush_block_snd, flush_block_fst, flush_block_only_eq. cbv zeta.
  replace (negb (1 =? 0)) with true by reflexivity.
  (* zlib 1.4 (                  ; STATEMENT CHANGE as D6P/DeflHuff6p_3.from_fbt): the 1.4 tail block (fin4e_blk)
     reads pending and wrap; wrap (unchanged by the flush) and the pending bound are carried to it *)
  intros Hwr.
  pose proof (DeflSlow6_9p.tfb_wrap6p X (if 0 <=? ds_block_start X then Some (wrap32 (ds_block_start X)) else None) (wrap64 (ds_strstart X - ds_block_start X)) 1) as W8.
  revert Hstr8 HREST HDI2 W8.
  generalize (tr_flush_block X (if 0 <=? ds_block_start X then Some (wrap32 (ds_block_start X)) else None) (wrap64 (ds_strstart X - ds_block_start X)) 1).
  intros X8 Hstr8 HREST HDI2 W8.
  pose proof (avail_bound _ _ _ HDI2) as Hav8.
  assert (W10 : ds_wrap (tr_flush_bits (set_block_start X8 (ds_strstart X8))) = ds_wrap X)
    by (rewrite DeflSlow6_9p.tfbits_wrap6p; destruct X8; exact W8).
  assert (A10' : 0 <= cs_avail_out (ds_strm (tr_flush_bits (set_block_start X8 (ds_strstart X8)))))
    by (rewrite DeflSlow6_9p.tfbits_strm6p; destruct X8; cbn in Hav8 |- *; lia).
  pose proof HREST as HR'. cbv zeta in HR'. destruct HR' as (_ & _ & Hp10 & _).
  destruct (fp_seqT ((waddr! (AddrP.f_deflate_rle + 0x470)) : word) ((waddr! (AddrP.f_deflate_rle + 0x488)) : word) ((waddr! (AddrP.f_deflate_rle + 0x4ac)) : word) ((waddr! (AddrP.f_deflate_rle + 0x4f4)) : word)
              ltac:(left; repeat split; reflexivity) regs0 R2 m1 m2 X8 HDI2 (DeflRle6p_1.HREGS_TREGS _ _ _ _ HRG2) HK2 Hstr8 HREST)
    as (R6 & m6 & Hms6 & HDI6 & HRG6 & HK6).
  cbv zeta in HDI6. revert HDI6 W10 A10' Hp10. generalize (tr_flush_bits (set_block_start X8 (ds_strstart X8))); intros X10 HDI6 W10 A10' Hp10.
  assert (P11 : 0 <= ds_pending (if fp_len X10 =? 0 then X10 else fp_tail X10 (fp_len X10)) < 2 ^ 31).
  { destruct (Z.eqb_spec (fp_len X10) 0); [lia|]. rewrite DeflSlow6_9p.fptail_pending6p.
    destruct (DeflSlow6_6p.fp_len_eq X10 ltac:(lia) ltac:(lia)) as (_ & Hl1 & Hl2). lia. }
  assert (W11 : ds_wrap (if fp_len X10 =? 0 then X10 else fp_tail X10 (fp_len X10)) = ds_wrap X).
  { destruct (_ =? 0); [exact W10 | rewrite DeflSlow6_9p.fptail_wrap6p; exact W10]. }
  revert HDI6 P11 W11.
  generalize (if fp_len X10 =? 0 then X10 else fp_tail X10 (fp_len X10)); intros X11 HDI6 P11 W11.
  pose proof (avail_bound _ _ _ HDI6) as Hav11.
  destruct (fin4e_blk R6 m1 m6 X11 HDI6 HRG6 Hav11 P11 ltac:(rewrite W11; exact Hwr)) as (R8 & Hms8 & HRG8 & Z10 & Hfr8).
  assert (HK8 : KEEP regs0 R8) by (keep_via HK6 Hfr8).
  exists R8, m6. split; [exact HDI6|]. split; [exact HK8|].
  split; [eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms6 | exact Hms8]|].
  split; [| destruct HRG8 as (_ & W2); exact W2].
  rewrite Z10.
  destruct (cs_avail_out (ds_strm X11) =? 0); destruct (ds_pending X11 =? 0); destruct (ds_wrap X11 =? 0); reflexivity.
Qed.

Lemma from_fin : forall regs0 regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS regs -> KEEP regs0 regs ->
  getr regs 10 = zw S -> getr regs 11 = zw (fb_bufp X) -> getr regs 12 = zw (fb_len X) ->
  getr regs 13 = zw 0 -> getr regs 1 = ((waddr! (AddrP.f_deflate_rle + 0x538)) : word) ->
  flush_ok X 0 ->
  exists R M,
    DI m1 M (fst (flush_block X 0)) /\ KEEP regs0 R
    /\ msteps DPImg.psegs (mkst regs ((waddr! AddrP.f__tr_flush_block) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_rle + 0x5cc)) : word) M s6p_rom)
    /\ getr R 10 = zw (match snd (flush_block X 0) with Some bs => bs_code bs | None => 1 end)
    /\ getr R 2 = zw SP.
Proof using HWF MEMCPY MEMSET TFB TFBITS.
  intros regs0 regs m1 m X HDI HRG HK A10 A11 A12 A13 A1 HFO.
  pose proof (di_sizes _ _ _ HDI) as (Ews & Ehs & Elbs). pose proof (wf_wsz _ HWF) as Wws.
  pose proof HFO as HFO'. unfold flush_ok6p in HFO'. rewrite Elbs, Ews in HFO'.
  destruct HFO' as (_ & _ & Hsb & Hbs & Hstr & Hs31 & _ & Hstr8 & HREST).
  pose proof HRG as (P8 & P2 & _).
  destruct (call_fb_at regs0 regs m1 m X ((waddr! (AddrP.f_deflate_rle + 0x538)) : word) 0 HDI HK ltac:(retok) HFO ltac:(lia) A10 A11 A12 A13 P2 A1)
    as (R2 & m2 & Hms2 & HDI2 & HK2 & Hfr2).
  assert (HRG2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS R2) by exact (HREGS_fbc _ _ HRG Hfr2).
  rewrite flush_block_fst, flush_block_snd, flush_block_fst, flush_block_only_eq. cbv zeta.
  replace (negb (0 =? 0)) with false by reflexivity.
  revert Hstr8 HREST HDI2.
  generalize (tr_flush_block X (if 0 <=? ds_block_start X then Some (wrap32 (ds_block_start X)) else None) (wrap64 (ds_strstart X - ds_block_start X)) 0).
  intros X8 Hstr8 HREST HDI2.
  destruct (fp_seqT ((waddr! (AddrP.f_deflate_rle + 0x538)) : word) ((waddr! (AddrP.f_deflate_rle + 0x550)) : word) ((waddr! (AddrP.f_deflate_rle + 0x574)) : word) ((waddr! (AddrP.f_deflate_rle + 0x5bc)) : word)
              ltac:(right; repeat split; reflexivity) regs0 R2 m1 m2 X8 HDI2 (DeflRle6p_1.HREGS_TREGS _ _ _ _ HRG2) HK2 Hstr8 HREST)
    as (R6 & m6 & Hms6 & HDI6 & HRG6 & HK6).
  cbv zeta in HDI6. revert HDI6. generalize (tr_flush_bits (set_block_start X8 (ds_strstart X8))); intros X10.
  generalize (if fp_len X10 =? 0 then X10 else fp_tail X10 (fp_len X10)); intros X11 HDI6.
  pose proof (avail_bound _ _ _ HDI6) as Hav11.
  destruct (fin0e_blk R6 m1 m6 X11 HDI6 HRG6 Hav11) as (R8 & Hms8 & HRG8 & Z10 & Hfr8).
  assert (HK8 : KEEP regs0 R8) by (keep_via HK6 Hfr8).
  exists R8, m6. split; [exact HDI6|]. split; [exact HK8|].
  split; [eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms6 | exact Hms8]|].
  split; [| destruct HRG8 as (_ & W2); exact W2].
  rewrite Z10. destruct (cs_avail_out (ds_strm X11) =? 0); reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* One iteration                                                       *)
(* ------------------------------------------------------------------ *)

Definition EXITS (regs : bvmap 5 word) (pc : word) (m : word -> option byte)
           (R : bvmap 5 word) (M : word -> option byte) (r : deflate_state * loop_out) : Prop :=
  match snd r with
  | LCont => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS R /\ msteps DPImg.psegs (mkst regs pc m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_rle + 0x90)) : word) M s6p_rom)
  | LBreak => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS R /\ msteps DPImg.psegs (mkst regs pc m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_rle + 0x414)) : word) M s6p_rom)
  | LRet bs => getr R 10 = zw (bs_code bs) /\ getr R 2 = zw SP
               /\ msteps DPImg.psegs (mkst regs pc m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_rle + 0x5cc)) : word) M s6p_rom)
  end.

Lemma EXITS_pre : forall regs regs' (pc pc' : word) m m' R M r,
  msteps DPImg.psegs (mkst regs pc m s6p_rom) (mkst regs' pc' m' s6p_rom) ->
  EXITS regs' pc' m' R M r -> EXITS regs pc m R M r.
Proof using .
  intros regs regs' pc pc' m m' R M [X o] Hms HE. unfold EXITS in *. cbn [fst snd] in *.
  destruct o as [| |bs].
  - destruct HE as (A & B). split; [exact A | eapply msteps_trans; [exact Hms | exact B]].
  - destruct HE as (A & B). split; [exact A | eapply msteps_trans; [exact Hms | exact B]].
  - destruct HE as (A & A' & B). split; [exact A|]. split; [exact A' | eapply msteps_trans; [exact Hms | exact B]].
Qed.

(* after a tally: the symbol buffer full -> the loop's flush; else the loop head *)
Lemma from_bf : forall regs0 regs m1 m (X' : deflate_state) (b : bool),
  DI m1 m X' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS regs -> KEEP regs0 regs -> getr regs 10 = zw (ds_strstart X') ->
  (b = true -> flush_ok X' 0) ->
  exists R M, DI m1 M (fst (r_bf X' b)) /\ KEEP regs0 R
    /\ EXITS regs (if b then ((waddr! (AddrP.f_deflate_rle + 0x1fc)) : word) else ((waddr! (AddrP.f_deflate_rle + 0x90)) : word)) m R M (r_bf X' b).
Proof using HWF MEMCPY MEMSET TFB TFBITS.
  intros regs0 regs m1 m X' b HDI HRG HK Q10 HFB. unfold r_bf.
  destruct b.
  - destruct (from_fb regs0 regs m1 m X' HDI HRG HK Q10 (HFB eq_refl)) as (R & M & HDI' & HK' & HX).
    (* generalize the whole pair first: a cbn over [fst (flush_block ..)] makes the kernel evaluate flush_block *)
    revert HDI' HX. destruct (flush_block X' 0) as [X2 o]. intros HDI' HX. cbn [fst snd] in HDI', HX |- *.
    exists R, M. destruct o as [bs|]; cbn [fst snd].
    + split; [exact HDI'|]. split; [exact HK'|]. unfold EXITS. cbn [snd]. destruct HX as (Hms & B10 & B2).
      split; [exact B10|]. split; [exact B2 | exact Hms].
    + split; [exact HDI'|]. split; [exact HK'|]. unfold EXITS. cbn [snd]. destruct HX as (Hms & HRG').
      split; [exact HRG' | exact Hms].
  - exists regs, m. cbn [fst snd]. split; [exact HDI|]. split; [exact HK|].
    unfold EXITS. cbn [snd]. split; [exact HRG | apply mst_refl].
Qed.

(* the literal tally from +0x174 (a0 = strstart, a1 = sym_next) *)
Lemma from_lit : forall regs0 regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS regs -> KEEP regs0 regs ->
  getr regs 10 = zw (ds_strstart X) -> getr regs 11 = zw (ds_sym_next X) ->
  0 <= ds_strstart X -> 1 <= ds_lookahead X -> ds_strstart X + ds_lookahead X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (ds_sym_next X + 3 = ds_sym_end X -> flush_ok (rlit_st X) 0) ->
  exists R M, DI m1 M (fst (r_bf (rlit_st X) (ds_sym_next X + 3 =? ds_sym_end X))) /\ KEEP regs0 R
    /\ EXITS regs ((waddr! (AddrP.f_deflate_rle + 0x16c)) : word) m R M (r_bf (rlit_st X) (ds_sym_next X + 3 =? ds_sym_end X)).
Proof using HWF MEMCPY MEMSET TFB TFBITS.
  intros regs0 regs m1 m X HDI HRG HK Q10 Q11 Hs0 Hl1 Hsl Hsn0 Hsn3 Hse Hwb Hfc HFB.
  destruct (lit_blk regs m1 m X HDI HRG Q10 Q11 Hs0 Hl1 Hsl Hsn0 Hsn3 Hse Hwb Hfc) as (R1 & M1 & Hms1 & HDI1 & HRG1 & A10 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  assert (Q10' : getr R1 10 = zw (ds_strstart (rlit_st X))) by (rewrite A10; reflexivity).
  destruct (from_bf regs0 R1 m1 M1 (rlit_st X) (ds_sym_next X + 3 =? ds_sym_end X) HDI1 HRG1 HK1 Q10'
              ltac:(intros Hb; apply HFB; apply Z.eqb_eq; exact Hb)) as (R & M & HDI' & HK' & HX).
  exists R, M. split; [exact HDI'|]. split; [exact HK'|].
  refine (EXITS_pre _ _ _ _ _ _ _ _ _ _ HX). unfold DeflRle6p_3.rlit_pc in Hms1.
  destruct (ds_sym_next X + 3 =? ds_sym_end X); exact Hms1.
Qed.

(* the match from the scan's join at +0x340 (a2 = the run v): match_length := v, then the distance-1 tally *)
Lemma from_dist : forall regs0 regs m1 m X v,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS regs -> KEEP regs0 regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.LOC m -> getr regs 12 = zw v ->
  3 <= v <= 258 -> v <= ds_lookahead X <= 2 * ws -> 0 <= ds_strstart X ->
  ds_strstart X + ds_lookahead X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 65536) ->
  (ds_sym_next (set_match_length X v) + 3 = ds_sym_end (set_match_length X v) -> flush_ok (rdist_st (set_match_length X v)) 0) ->
  exists R M,
    DI m1 M (fst (r_bf (rdist_st (set_match_length X v))
                       (ds_sym_next (set_match_length X v) + 3 =? ds_sym_end (set_match_length X v)))) /\ KEEP regs0 R
    /\ EXITS regs ((waddr! (AddrP.f_deflate_rle + 0x330)) : word) m R M
             (r_bf (rdist_st (set_match_length X v)) (ds_sym_next (set_match_length X v) + 3 =? ds_sym_end (set_match_length X v))).
Proof using HWF MEMCPY MEMSET TFB TFBITS.
  intros regs0 regs m1 m X v HDI HRG HK HLC Q12 Hv Hlk Hs0 Hsl Hsn0 Hsn3 Hse Hfc Hfd HFB.
  destruct (mdist_blk regs m1 m X v HDI HRG HLC Q12 Hv Hlk Hs0 Hsl Hsn0 Hsn3 Hse Hfc Hfd) as (R1 & M1 & Hms1 & HDI1 & HRG1 & A10 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  assert (Q10 : getr R1 10 = zw (ds_strstart (rdist_st (set_match_length X v)))) by (rewrite A10; reflexivity).
  destruct (from_bf regs0 R1 m1 M1 (rdist_st (set_match_length X v))
              (ds_sym_next (set_match_length X v) + 3 =? ds_sym_end (set_match_length X v)) HDI1 HRG1 HK1 Q10
              ltac:(intros Hb; apply HFB; apply Z.eqb_eq; exact Hb)) as (R & M & HDI' & HK' & HX).
  exists R, M. split; [exact HDI'|]. split; [exact HK'|].
  refine (EXITS_pre _ _ _ _ _ _ _ _ _ _ HX). unfold DeflRle6p_3.rdist_pc in Hms1.
  change (ds_sym_next (set_match_length X v)) with (ds_sym_next X).
  change (ds_sym_end (set_match_length X v)) with (ds_sym_end X).
  destruct (ds_sym_next X + 3 =? ds_sym_end X); exact Hms1.
Qed.

(* the dispatch after the fill, from +0x170 (literal with match_length 0) or +0xd8 (the scan); a0 = strstart and
   a1 = lookahead on entry *)
Lemma from_post : forall regs0 regs m1 m X1,
  DI m1 m (set_match_length X1 0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS regs -> KEEP regs0 regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.LOC m1 -> rrest_ok FBSAFE ws X1 ->
  getr regs 10 = zw (ds_strstart X1) -> getr regs 11 = zw (ds_lookahead X1) ->
  exists R M, DI m1 M (fst (r_rest X1)) /\ KEEP regs0 R
    /\ EXITS regs (if (ds_lookahead X1 <? 3) || (ds_strstart X1 =? 0) then ((waddr! (AddrP.f_deflate_rle + 0x168)) : word)
                   else ((waddr! (AddrP.f_deflate_rle + 0xd0)) : word)) m R M (r_rest X1).
Proof using HWF MEMCPY MEMSET TFB TFBITS.
  intros regs0 regs m1 m X1 HDI HRG HK HL1 RR Q10 Q11.
  destruct RR as (Hs0 & Hl1 & Hsl & H258 & Hsn0 & Hsn3 & Hse & Hwb & Hfc & Hfd & HFB). cbv zeta in HFB.
  pose proof (di_sizes _ _ _ HDI) as (Ews & Ehs & Elbs). dsred in Ews. dsred in Ehs. dsred in Elbs.
  pose proof (wf_wsz _ HWF) as Wws. pose proof (wf_lbs _ HWF) as Wlbs.
  (* the projections of the state after match_length := 0, as equations lia can use *)
  assert (EX0 : ds_strstart (set_match_length X1 0) = ds_strstart X1 /\ ds_lookahead (set_match_length X1 0) = ds_lookahead X1
                /\ ds_sym_next (set_match_length X1 0) = ds_sym_next X1 /\ ds_sym_end (set_match_length X1 0) = ds_sym_end X1
                /\ ds_match_length (set_match_length X1 0) = 0) by (dsred; repeat split).
  destruct EX0 as (EX0s & EX0l & EX0n & EX0e & EX0m).
  (* the literal with match_length 0, from +0x170 *)
  assert (LIT0 : forall R0 pc, msteps DPImg.psegs (mkst regs pc m s6p_rom) (mkst R0 ((waddr! (AddrP.f_deflate_rle + 0x168)) : word) m s6p_rom) ->
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS R0 -> KEEP regs0 R0 -> getr R0 10 = zw (ds_strstart X1) -> r_ml (set_match_length X1 0) = 0 ->
            exists R M, DI m1 M (fst (r_rest X1)) /\ KEEP regs0 R /\ EXITS regs pc m R M (r_rest X1)).
  { intros R0 pc Hms0 HRG0 HK0 Q10' Ez.
    rewrite (r_rest_lit0 X1 Ez).
    assert (Es2 : r_scan_st X1 = set_match_length X1 0) by (unfold r_scan_st; rewrite Ez; reflexivity).
    rewrite Es2 in HFB. rewrite EX0m in HFB. change (MIN_MATCH <=? 0) with false in HFB. cbv iota in HFB.
    destruct (lit0_blk R0 m1 m (set_match_length X1 0) HDI HRG0 ltac:(lia)) as (R1 & Hms1 & HRG1 & A11 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by (keep_via HK0 Hfr1).
    assert (A10 : getr R1 10 = zw (ds_strstart (set_match_length X1 0))) by (rewrite (Hfr1 10%bv eq_refl), EX0s; exact Q10').
    destruct (from_lit regs0 R1 m1 m (set_match_length X1 0) HDI HRG1 HK1 A10 A11 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) Hwb Hfc HFB) as (R & M & A & B & C).
    exists R, M. split; [exact A|]. split; [exact B|].
    refine (EXITS_pre _ _ _ _ _ _ _ _ _ _ C). eapply msteps_trans; [exact Hms0 | exact Hms1]. }
  destruct ((ds_lookahead X1 <? 3) || (ds_strstart X1 =? 0))%bool eqn:Elit.
  - (* no scan: r_ml = 0 *)
    apply LIT0 with (R0 := regs); [apply mst_refl | exact HRG | exact HK | exact Q10 |].
    unfold r_ml. rewrite EX0l, EX0s.
    apply Bool.orb_true_iff in Elit. destruct Elit as [E|E].
    + apply Z.ltb_lt in E. replace (MIN_MATCH <=? ds_lookahead X1) with false by (symmetry; apply Z.leb_gt; unfold MIN_MATCH; lia). reflexivity.
    + apply Z.eqb_eq in E. rewrite E. destruct (MIN_MATCH <=? ds_lookahead X1); reflexivity.
  - apply Bool.orb_false_iff in Elit. destruct Elit as [E3 E0]. apply Z.ltb_ge in E3. apply Z.eqb_neq in E0.
    assert (A10 : getr regs 10 = zw (ds_strstart (set_match_length X1 0))) by (rewrite EX0s; exact Q10).
    assert (Hs1 : 1 <= ds_strstart (set_match_length X1 0)) by lia.
    assert (HD258 : ds_strstart (set_match_length X1 0) + MAX_MATCH < 2 * ws) by (rewrite EX0s; apply H258; [unfold MIN_MATCH; lia | lia]).
    destruct (scan3_blk regs m1 m (set_match_length X1 0) HDI HRG A10 Hs1 HD258 Hwb) as (R1 & Hms1 & HRG1 & HOK & Hfr1).
    assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
    unfold DeflRle6p_1.scan3_pc in Hms1.
    revert Hms1 HOK. destruct (r_ok3 (set_match_length X1 0)) eqn:Eok; intros Hms1 HOK.
    + (* the run: scan loop, then the match tally from the join *)
      destruct (HOK eq_refl) as (B13 & B12 & B14 & B15).
      assert (Hpv : 0 <= arr_get (ds_window (set_match_length X1 0)) (ds_strstart (set_match_length X1 0) - 1) < 256)
        by (apply Hwb; lia).
      assert (B11 : getr R1 11 = zw (ds_lookahead (set_match_length X1 0))) by (rewrite (Hfr1 11%bv eq_refl), EX0l; exact Q11).
      destruct (scan_loop 32 R1 m1 m (set_match_length X1 0) _ 0 HDI HRG1 ltac:(reflexivity) ltac:(lia) Hs1 HD258 Hpv
                  ltac:(lia) Hwb B13 B12 B14 ltac:(rewrite B15; reflexivity) B11) as (R2 & Hms2 & HRG2 & C11 & C12 & Hfr2).
      assert (HK2 : KEEP regs0 R2) by (keep_via HK1 Hfr2).
      pose proof (rle_loop_bnd 32 0 (ds_window (set_match_length X1 0))
                    (arr_get (ds_window (set_match_length X1 0)) (ds_strstart (set_match_length X1 0) - 1))
                    (ds_strstart (set_match_length X1 0)) ltac:(reflexivity) ltac:(lia)) as Hscb.
      unfold MAX_MATCH in C12.
      revert C12 Hscb.
      remember (rle_cmp_loop 33 (ds_window (set_match_length X1 0))
                  (arr_get (ds_window (set_match_length X1 0)) (ds_strstart (set_match_length X1 0) - 1))
                  (ds_strstart (set_match_length X1 0) + 2 + 8 * 0) (ds_strstart (set_match_length X1 0) + 258)) as sc eqn:Esc.
      intros C12 Hscb.
      set (v := DeflRle6p_2.mlc (set_match_length X1 0) sc) in C12.
      assert (Eml : r_ml (set_match_length X1 0) = v).
      { rewrite (r_ml_eq (set_match_length X1 0) ltac:(lia) ltac:(lia) Eok). cbv zeta. unfold MAX_MATCH. rewrite <- Esc.
        unfold v, DeflRle6p_2.mlc. reflexivity. }
      assert (Hv : 3 <= v <= 258 /\ v <= ds_lookahead X1).
      { unfold v, DeflRle6p_2.mlc. rewrite EX0l, EX0s.
        destruct (Z.ltb_spec (ds_lookahead X1) (sc - ds_strstart X1)); rewrite EX0s in Hscb; lia. }
      rewrite (r_rest_dist X1 v Eml ltac:(unfold MIN_MATCH; lia)).
      assert (Es2 : r_scan_st X1 = set_match_length (set_match_length X1 0) v) by (unfold r_scan_st; rewrite Eml; reflexivity).
      rewrite Es2 in HFB.
      assert (EX2m : ds_match_length (set_match_length (set_match_length X1 0) v) = v) by (dsred; reflexivity).
      rewrite EX2m in HFB. replace (MIN_MATCH <=? v) with true in HFB by (symmetry; apply Z.leb_le; unfold MIN_MATCH; lia).
      cbv iota in HFB.
      destruct (from_dist regs0 R2 m1 m (set_match_length X1 0) v HDI HRG2 HK2 (LOC_DI _ _ _ HL1 HDI) C12
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  Hfc Hfd HFB) as (R & M & A & B & C).
      exists R, M. split; [exact A|]. split; [exact B|].
      refine (EXITS_pre _ _ _ _ _ _ _ _ _ _ C).
      eapply msteps_trans; [exact Hms1 | exact Hms2].
    + (* the first three bytes differ: the literal, match_length 0 *)
      apply LIT0 with (R0 := R1); [exact Hms1 | exact HRG1 | exact HK1 | rewrite (Hfr1 10%bv eq_refl); exact Q10 |].
      unfold r_ml. rewrite Eok. destruct ((MIN_MATCH <=? ds_lookahead (set_match_length X1 0)) && (0 <? ds_strstart (set_match_length X1 0))); reflexivity.
Qed.

Lemma trip : forall regs0 regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS regs -> KEEP regs0 regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.LOC m1 -> rstep_ok FBSAFE ws hs X flush ->
  exists R M, DI m1 M (fst (r_body X flush)) /\ KEEP regs0 R
    /\ EXITS regs ((waddr! (AddrP.f_deflate_rle + 0x90)) : word) m R M (r_body X flush).
Proof using ADLER HWF MEMCPY MEMSET TFB TFBITS.
  intros regs0 regs m1 m X HDI HRG HK HL1 (Hlk0 & Hfw & Hlk1 & Hst1 & HREST).
  pose proof (wf_wsz _ HWF) as Wws.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.head_blk regs m1 m X HDI HRG Hlk0) as (R1 & Hms1 & HRG1 & HLO & HHI & A2 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  unfold DeflRle6p_1.head_pc in Hms1. unfold r_body.
  revert Hms1. destruct (Z.leb_spec (ds_lookahead X) 258) as [Hlo|Hhi]; intros Hms1.
  - rewrite (r_fill_lo X flush ltac:(unfold MAX_MATCH; lia)) in Hlk1, Hst1, HREST |- *. cbn [fst snd] in Hlk1, Hst1, HREST |- *.
    destruct (HLO Hlo) as [B10 B1]. destruct (Hfw ltac:(unfold MAX_MATCH; lia)) as (Hfwf & Hwrap).
    destruct (call_fw R1 m1 m X ((waddr! (AddrP.f_deflate_rle + 0xa0)) : word) HDI ltac:(retok) Hfwf
                ltac:(rewrite MIN_LOOKAHEAD_eq; lia) Hwrap B1 A2 B10)
      as (R2 & M2 & Hms2 & HDI2 & _ & C2 & _ & Hfr2).
    assert (HK2 : KEEP regs0 R2) by (keep_via HK1 Hfr2).
    assert (HRG2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS R2) by exact (HREGS_fw R1 R2 HRG1 Hfr2).
    revert Hlk1 Hst1 HREST HDI2. generalize (fill_window X). intros X1 Hlk1 Hst1 HREST HDI2.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.fillr_blk R2 m1 M2 X1 HDI2 HRG2 Hlk1 ltac:(lia))
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & Q11 & Q10 & Hfr3).
    assert (HK3 : KEEP regs0 R3) by (keep_via HK2 Hfr3).
    assert (Hms13 : forall pc, msteps DPImg.psegs (mkst R2 ((waddr! (AddrP.f_deflate_rle + 0xa0)) : word) M2 s6p_rom) (mkst R3 pc M3 s6p_rom) ->
                    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_rle + 0x90)) : word) m s6p_rom) (mkst R3 pc M3 s6p_rom)).
    { intros pc H. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact H]. }
    unfold DeflRle6p_1.fillr_pc, DeflRle6p_1.fillr_st in Hms3, HDI3. unfold MAX_MATCH in HREST |- *.
    revert Hms3 HDI3 HREST Q10.
    destruct ((ds_lookahead X1 <=? 258) && (flush =? 0))%bool eqn:Enm; intros Hms3 HDI3 HREST Q10;
      cbn [orb negb fst snd] in Hms3, HDI3, HREST, Q10 |- *.
    + destruct (brk0_blk R3 M3 HRG3) as (R4 & Hms4 & HRG4 & Z10 & Hfr4).
      exists R4, M3. split; [exact HDI3|]. split; [keep_via HK3 Hfr4|].
      unfold EXITS. cbn [snd bs_code]. split; [exact Z10|]. split; [destruct HRG4 as (_ & W2 & _); exact W2|].
      eapply msteps_trans; [apply Hms13; exact Hms3 | exact Hms4].
    + revert Hms3 HDI3 HREST Q10. destruct (Z.eqb_spec (ds_lookahead X1) 0) as [L0|L0]; intros Hms3 HDI3 HREST Q10;
        cbn [orb] in Hms3, HDI3, HREST |- *.
      * exists R3, M3. split; [exact HDI3|]. split; [exact HK3|].
        unfold EXITS. cbn [snd]. split; [exact HRG3 | apply Hms13; exact Hms3].
      * destruct (from_post regs0 R3 m1 M3 X1 HDI3 HRG3 HK3 HL1 (HREST eq_refl) (Q10 L0 eq_refl) Q11)
          as (R' & M & A & B & C).
        exists R', M. split; [exact A|]. split; [exact B|].
        exact (EXITS_pre _ _ _ _ _ _ _ _ _ ltac:(apply Hms13; exact Hms3) C).
  - rewrite (r_fill_hi X flush ltac:(unfold MAX_MATCH; lia)) in Hlk1, Hst1, HREST |- *. cbn [fst snd] in Hlk1, Hst1, HREST |- *.
    pose proof (HHI ltac:(lia)) as B11.
    destruct (nofill_blk R1 m1 m X HDI HRG1 ltac:(lia)) as (R2 & M2 & Hms2 & HDI2 & HRG2 & A10 & Hfr2).
    assert (HK2 : KEEP regs0 R2) by (keep_via HK1 Hfr2).
    destruct (from_post regs0 R2 m1 M2 X HDI2 HRG2 HK2 HL1 (HREST eq_refl) A10
                ltac:(rewrite (Hfr2 11%bv eq_refl); exact B11)) as (R' & M & A & B & C).
    exists R', M. split; [exact A|]. split; [exact B|].
    refine (EXITS_pre _ _ _ _ _ _ _ _ _ _ C).
    eapply msteps_trans; [exact Hms1|]. unfold DeflRle6p_1.nofill_pc in Hms2.
    replace (ds_lookahead X <? 3) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb]. exact Hms2.
Qed.

(* ------------------------------------------------------------------ *)
(* The loop and the tail                                               *)
(* ------------------------------------------------------------------ *)

(* the wrapper at the loop's break, for the 1.4 tail block (                  ; as       's D6U/DeflRle6u_5.rbrk_wrap):
   the break comes out of the fill, where rstep_ok gives rb_wrap, and fill_window keeps wrap *)
Lemma r_bf_nb : forall s b, snd (r_bf s b) <> LBreak.
Proof using . intros s [|]; unfold r_bf; [destruct (snd (flush_block s 0))|]; cbn [snd]; discriminate. Qed.
Lemma r_rest_nb : forall s, snd (r_rest s) <> LBreak.
Proof using . intros s. unfold r_rest. cbv zeta. destruct (MIN_MATCH <=? _); apply r_bf_nb. Qed.
Lemma rbrk_wrap : forall FB w0 h0 X fl, rstep_ok FB w0 h0 X fl -> snd (r_body X fl) = LBreak ->
  0 <= ds_wrap (fst (r_body X fl)) < 2 ^ 31.
Proof using .
  intros FB w0 h0 X fl (Hlk0 & Hfw & _) H. unfold r_body in H |- *.
  destruct (Z_le_gt_dec (ds_lookahead X) MAX_MATCH) as [LE|GT].
  - rewrite (r_fill_lo X fl LE) in H |- *. cbn [fst snd] in H |- *. revert H.
    destruct ((ds_lookahead (fill_window X) <=? MAX_MATCH) && (fl =? 0)); cbn [fst snd]; [intros H; discriminate H|].
    destruct (ds_lookahead (fill_window X) =? 0); cbn [fst snd]; intros H.
    + rewrite DeflSlow6_11p.fill_wrap.
      destruct (RbWrap6u.rb_wrap_cases _ (proj2 (Hfw LE))) as [W|[W|W]]; rewrite W; lia.
    + exfalso. exact (r_rest_nb _ H).
  - rewrite (r_fill_hi X fl ltac:(lia)) in H. cbn [fst snd] in H. exfalso. exact (r_rest_nb _ H).
Qed.

Definition LEXIT (regs : bvmap 5 word) (pc : word) (m : word -> option byte)
           (R : bvmap 5 word) (M : word -> option byte) (r : deflate_state * option block_state) : Prop :=
  match snd r with
  | None => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS R /\ 0 <= ds_wrap (fst r) < 2 ^ 31
            /\ msteps DPImg.psegs (mkst regs pc m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_rle + 0x414)) : word) M s6p_rom)
  | Some bs => getr R 10 = zw (bs_code bs) /\ getr R 2 = zw SP
               /\ msteps DPImg.psegs (mkst regs pc m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_rle + 0x5cc)) : word) M s6p_rom)
  end.

Lemma loop_run : forall n regs0 regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS regs -> KEEP regs0 regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.LOC m1 -> rloop_ok FBSAFE ws hs n X flush ->
  exists R M, DI m1 M (fst (deflate_rle_loop n X flush)) /\ KEEP regs0 R
    /\ LEXIT regs ((waddr! (AddrP.f_deflate_rle + 0x90)) : word) m R M (deflate_rle_loop n X flush).
Proof using ADLER HWF MEMCPY MEMSET TFB TFBITS.
  induction n as [|n IH]; intros regs0 regs m1 m X HDI HRG HK HL1 HLO; [destruct HLO|].
  rewrite rloop_ok_S in HLO. destruct HLO as [HTO HLO]. rewrite rloop_step.
  destruct (trip regs0 regs m1 m X HDI HRG HK HL1 HTO) as (R1 & M1 & HDI1 & HK1 & HX1).
  (* 1.4 (       , as       's D6U/DeflRle6u_5): the break's wrapper range goes to the tail (LEXIT's new conjunct;
     STATEMENT CHANGE) *)
  pose proof (rbrk_wrap _ _ _ _ _ HTO) as Hbw.
  unfold EXITS in HX1. revert HLO HDI1 HX1 Hbw. generalize (fst (r_body X flush)). intros X' HLO HDI1 HX1 Hbw.
  destruct (snd (r_body X flush)) as [| |bs].
  - destruct HX1 as (HRG1 & Hms1).
    destruct (IH regs0 R1 m1 M1 X' HDI1 HRG1 HK1 HL1 HLO) as (R & M & HDI' & HK' & HX').
    exists R, M. split; [exact HDI'|]. split; [exact HK'|].
    unfold LEXIT in *. destruct (snd (deflate_rle_loop n X' flush)) as [bs|].
    + destruct HX' as (A & B & C). split; [exact A|]. split; [exact B|]. eapply msteps_trans; [exact Hms1 | exact C].
    + destruct HX' as (A & W & C). split; [exact A|]. split; [exact W|]. eapply msteps_trans; [exact Hms1 | exact C].
  - exists R1, M1. split; [exact HDI1|]. split; [exact HK1|]. unfold LEXIT. cbn [fst snd].
    destruct HX1 as (A & C). split; [exact A|]. split; [exact (Hbw eq_refl) | exact C].
  - exists R1, M1. split; [exact HDI1|]. split; [exact HK1|]. exact HX1.
Qed.

Lemma tail_run : forall regs0 regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflRle6p_5.FXG.Walk.HREGS regs -> KEEP regs0 regs -> 0 <= ds_wrap X < 2 ^ 31 -> htail_ok FBSAFE X flush ->
  exists R M, DI m1 M (fst (deflate_tail (set_insert X 0) flush)) /\ KEEP regs0 R
    /\ msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_rle + 0x414)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_rle + 0x5cc)) : word) M s6p_rom)
    /\ getr R 10 = zw (bs_code (snd (deflate_tail (set_insert X 0) flush))) /\ getr R 2 = zw SP.
Proof using HWF MEMCPY MEMSET TFB TFBITS.
  intros regs0 regs m1 m X HDI HRG HK HWX HT. unfold htail_ok in HT. cbv zeta in HT.
  destruct HT as (Hstr & Hbs & Hsn & HFIN & HFBT).
  destruct (brk_blk regs m1 m X HDI HRG Hstr
              ltac:(change (ds_block_start (set_insert X 0)) with (ds_block_start X) in Hbs; lia))
    as (R1 & M1 & Hms1 & HDI1 & HRG1 & Hfin & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  unfold DeflRle6p_4.brk_pc in Hms1.
  revert Hms1. destruct (Z.eqb_spec flush 4) as [F4|F4]; intros Hms1.
  - rewrite (htail_fin (set_insert X 0) flush F4).
    destruct (Hfin F4) as (A10 & A11 & A12 & A13 & A1).
    destruct (from_fbt regs0 R1 m1 M1 (set_insert X 0) HDI1 HRG1 HK1 A10 A11 A12 A13 A1 (HFIN F4) HWX)
      as (R & M & HDI' & HK' & Hms' & B10 & B2).
    revert HDI' B10. generalize (flush_block (set_insert X 0) 1). intros [X9 o] HDI' B10. cbn [fst snd] in HDI', B10 |- *.
    exists R, M. split; [exact HDI'|]. split; [exact HK'|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms']|].
    split; [| exact B2].
    destruct o as [bs|]; [revert B10; destruct (negb _ || negb _); intros B10|]; exact B10.
  - destruct (fina_blk R1 m1 M1 (set_insert X 0) HDI1 HRG1 Hstr ltac:(lia) Hsn) as (R4 & Hms4 & HRG4 & Z1 & Hargs & Hfr4).
    assert (HK4 : KEEP regs0 R4) by (keep_via HK1 Hfr4).
    unfold DeflRle6p_4.fina_pc in Hms4.
    revert Hms4. destruct (Z.eqb_spec (ds_sym_next (set_insert X 0)) 0) as [N0|N0]; intros Hms4.
    + rewrite (htail_none (set_insert X 0) flush F4 N0). cbn [fst snd bs_code].
      exists R4, M1. split; [exact HDI1|]. split; [exact HK4|].
      split; [eapply msteps_trans; [exact Hms1 | exact Hms4]|].
      split; [exact (Z1 N0) | destruct HRG4 as (_ & W2 & _); exact W2].
    + rewrite (htail_fbt (set_insert X 0) flush F4 N0).
      destruct (Hargs N0) as (A10 & A11 & A12 & A13 & A1).
      destruct (from_fin regs0 R4 m1 M1 (set_insert X 0) HDI1 HRG4 HK4 A10 A11 A12 A13 A1 (HFBT F4 N0))
        as (R & M & HDI' & HK' & Hms' & B10 & B2).
      revert HDI' B10. generalize (flush_block (set_insert X 0) 0). intros [X9 o] HDI' B10. cbn [fst snd] in HDI', B10 |- *.
      exists R, M. split; [exact HDI'|]. split; [exact HK'|].
      split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms4 | exact Hms']|].
      split; [exact (hcode_blk _ _ B10) | exact B2].
Qed.

(* ------------------------------------------------------------------ *)
(* The whole function                                                  *)
(* ------------------------------------------------------------------ *)

Lemma DI_fin : forall m1 m X, DI m1 m X -> agree_out [(sp - 128, 128)] mem m1 ->
  ZR6p m S p zp X /\ agree_out (ZRFo DRLE_FRAME6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m /\ rod6p m /\ ROM m
  /\ (forall x, mem x <> None -> m x <> None)
  /\ lzk ds X.
Proof using .
  intros m1 m X (HB & HR & HS3) Hag1.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  assert (HagO : agree_out (ZRFo DRLE_FRAME6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m).
  { eapply agree_out_trans.
    - eapply agree_out_weaken; [exact Hag1|]. unfold ZRFo, DRLE_FRAME6p. cbn [in_franges]. intros x Hx. lia.
    - eapply agree_out_weaken; [exact HAG|]. unfold DeflKit6p.GDo, ZRFo, DRLE_FRAME6p, DRLE_FR6p, ds6p_SIZE, zsl_SIZE. cbn [in_franges]. intros x Hx. lia. }
  split; [| split; [exact HagO | split; [exact HRC | split; [exact HRD | split; [exact HGR0|]]]]].
  - unfold ZR6p, ds6p_windowA, ds6p_prevA, ds6p_headA, ds6p_arrays. repeat (split; [assumption|]). exact Zo.
  - destruct HS3 as (E1 & E2 & E3). destruct HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
    pose proof HB as (_ & _ & _ & _ & Epbl & _). unfold lzk.
    repeat (split; [first [assumption | lia]|]). exact Hol.
Qed.

Lemma bvneq' : forall (r k : reg) (z : Z), (bv_unsigned r =? bv_unsigned k) = false -> bv_unsigned k = z -> bv_unsigned r <> z.
Proof using . intros r k z H <-. apply Z.eqb_neq. exact H. Qed.

Local Ltac bvlits :=
  repeat match goal with H : (_ || _)%bool = false |- _ => apply Bool.orb_false_elim in H; destruct H end;
  repeat match goal with H : (bv_unsigned ?r =? bv_unsigned ?k) = false |- _ =>
    let z := eval vm_compute in (bv_unsigned k) in pose proof (bvneq' r k z H eq_refl); clear H end.

Lemma reg_frame_fin : forall (R4 R3 regs : bvmap 5 word),
  getr R4 2 = getr regs 2 ->
  (forall r : reg, reg_in r [1; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = true -> getr R4 r = getr regs r) ->
  (forall r : reg, reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R4 r = getr R3 r) ->
  KEEP regs R3 ->
  forall r : reg, reg_in r LZ_CLOB = false -> getr R4 r = getr regs r.
Proof using .
  intros R4 R3 regs H2 Hrest Hfr [K3 K4] r Hr.
  pose proof (u5_range r) as Ur.
  destruct (reg_in r [1; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv) eqn:E1; [exact (Hrest r E1)|].
  destruct (bv_eqb r 2) eqn:E2.
  { assert (Er : r = 2%bv) by (apply bv_eq; unfold bv_eqb in E2; apply Z.eqb_eq in E2; exact E2). subst r. exact H2. }
  assert (E3 : reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false).
  { cbn [reg_in] in E1 |- *. rewrite E2. rewrite Bool.orb_false_l. exact E1. }
  rewrite (Hfr r E3).
  destruct (bv_eqb r 0) eqn:E0.
  { assert (Er : r = 0%bv) by (apply bv_eq; unfold bv_eqb in E0; apply Z.eqb_eq in E0; exact E0). subst r. reflexivity. }
  destruct (bv_eqb r 3) eqn:E3'.
  { assert (Er : r = 3%bv) by (apply bv_eq; unfold bv_eqb in E3'; apply Z.eqb_eq in E3'; exact E3'). subst r. exact K3. }
  destruct (bv_eqb r 4) eqn:E4'.
  { assert (Er : r = 4%bv) by (apply bv_eq; unfold bv_eqb in E4'; apply Z.eqb_eq in E4'; exact E4'). subst r. exact K4. }
  exfalso. unfold LZ_CLOB in Hr. cbn [reg_in] in Hr, E1, E3. unfold bv_eqb in *.
  bvlits. lia.
Qed.

Theorem deflate_rle_run : forall regs,
  rle_safe6p FBSAFE ds flush ->
  getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate_rle) : word) mem s6p_rom) (mkst R ra m' s6p_rom)
    /\ ZR6p m' S p zp (fst (deflate_rle ds flush))
    /\ getr R 10 = zw (bs_code (snd (deflate_rle ds flush)))
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out (ZRFo DRLE_FRAME6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_rle ds flush))))))) mem m'
    /\ rod6p m'
    /\ ROM m'
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ lzk ds (fst (deflate_rle ds flush)).
Proof using ADLER HWF MEMCPY MEMSET TFB TFBITS.
  intros regs (HLO & HTL) P10 P11 P2 P1.
  rewrite deflate_rle_eq.
  revert HLO HTL. generalize (lz_fuel ds). intros n HLO HTL.
  destruct (pro_blk regs P10 P11 P2 P1) as (R0 & M0 & Hms0 & HDI0 & HFRM & HL0 & HRG0 & Hfr0 & Hag0).
  assert (HK0 : KEEP regs R0).
  { unfold KEEP. rewrite (Hfr0 3%bv eq_refl), (Hfr0 4%bv eq_refl). split; reflexivity. }
  destruct (loop_run n regs R0 M0 M0 ds HDI0 HRG0 HK0 HL0 HLO) as (R3 & M3 & HDI3 & HK3 & HX3).
  unfold LEXIT in HX3.
  revert HTL HDI3 HX3. generalize (fst (deflate_rle_loop n ds flush)). intros XL HTL HDI3 HX3.
  assert (FIN : forall R M X (code : Z),
            DI M0 M X -> KEEP regs R -> getr R 10 = zw code -> getr R 2 = zw SP ->
            msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate_rle) : word) mem s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_rle + 0x5cc)) : word) M s6p_rom) ->
            exists R' m',
              msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate_rle) : word) mem s6p_rom) (mkst R' ra m' s6p_rom)
              /\ ZR6p m' S p zp X /\ getr R' 10 = zw code /\ getr R' 2 = zw sp
              /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R' r = getr regs r)
              /\ agree_out (ZRFo DRLE_FRAME6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m' /\ rod6p m' /\ ROM m'
              /\ (forall x, mem x <> None -> m' x <> None)
              /\ lzk ds X).
  { intros R M X code HDI HK A10 A2 Hms.
    destruct (epi_blk R regs M0 M X HDI (FRM_keep M0 M X regs HDI HFRM) P1 A2)
      as (R9 & Hms9 & B2 & B10 & Hrest & Hfr9).
    destruct (DI_fin M0 M X HDI Hag0) as (HZ & Hag & Hrc & Hrd & Hgr & Hk).
    exists R9, M. split; [eapply msteps_trans; [exact Hms | exact Hms9]|].
    split; [exact HZ|]. split; [rewrite B10; exact A10|]. split; [exact B2|].
    split; [apply (reg_frame_fin R9 R regs); [rewrite B2, P2; reflexivity | exact Hrest | exact Hfr9 | exact HK]|].
    split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr | exact Hk]. }
  destruct (snd (deflate_rle_loop n ds flush)) as [bs|].
  - destruct HX3 as (A10 & A2 & Hms3). cbn [fst snd].
    exact (FIN R3 M3 XL (bs_code bs) HDI3 HK3 A10 A2 ltac:(eapply msteps_trans; [exact Hms0 | exact Hms3])).
  - destruct HX3 as (HRG3 & HW3 & Hms3).
    destruct (tail_run regs R3 M0 M3 XL HDI3 HRG3 HK3 HW3 HTL) as (R4 & M4 & HDI4 & HK4 & Hms4 & A10 & A2).
    exact (FIN R4 M4 _ _ HDI4 HK4 A10 A2 ltac:(eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms3 | exact Hms4])).
Qed.

End Walk.

(* ------------------------------------------------------------------ *)
(* The lz contract                                                     *)
(* ------------------------------------------------------------------ *)

Theorem deflate_rle_run6p_ok :
  forall (ROM : (word -> option byte) -> Prop) (FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop),
    memcpy_run6p -> memset_run6p -> adler32_run6p ROM -> tr_flush_bits_run6p -> tr_flush_block_run6p FBSAFE ->
    rom_local6p ROM ->
    deflate_rle_run6p ROM (fun ds flush => DWF ds /\ rle_safe6p FBSAFE ds flush).
Proof.
  intros ROM FBSAFE MEMCPY MEMSET ADLER TFBITS TFB HRL.
  unfold deflate_rle_run6p, lz_contract6p.
  intros mem S p zp ds flush ra sp regs HL Hret HZR HROM [HWF HSAFE] Hfl P10 P11 P2 P1.
  assert (HKK : 0 <= DRLE_FR6p <= DRLE_FRAME6p) by (unfold DRLE_FRAME6p, DRLE_FR6p; lia).
  destruct (deflate_rle_run ROM mem S p zp ds flush ra sp
              {| dsh_L := HL; dsh_ret := Hret; dsh_zr := HZR; dsh_flush := Hfl; dsh_wf := HWF; dsh_rom := HROM; dsh_roml := HRL;
                 dsh_K := HKK |}
              MEMCPY MEMSET ADLER TFBITS FBSAFE TFB
              regs HSAFE P10 P11 P2 P1)
    as (R & m' & Hms & HZ & A10 & A2 & Hfr & Hag & Hrc & Hrd & Hgr & Hk).
  exists R, m'. unfold A6P_DEFLATE_RLE. replace (zw AddrP.f_deflate_rle) with ((waddr! AddrP.f_deflate_rle) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZ|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr | exact Hk].
Qed.
End FXG.
