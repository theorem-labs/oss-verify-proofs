(*           (Part D, unit E, E3 route (iii),           ): deflate_rle on the dsl image (D6U), the composition.
   The flush-block arms, the post-fill dispatch (literal, or the scan then the match or the literal) against
   [r_rest], one loop iteration against [r_body], the loop by fuel, the tail (deflate_huff's: insert := 0, the last
   flush), and the top theorem [deflate_rle_run6u_ok] (the lz contract at frame DRLE_FRAME6u under [rle_safe6u]).
   Same structure as DeflHuff6u_3 / DeflSlow6u_9; callees through DeflCall6u / FlushPend6u. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_4_free DeflSlow6_5_free DeflSlow6_5b_free DeflSlow6_6_free DeflSlow6_7_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u FlushPend6u DeflCall6u DeflHuff6u_M DeflHuff6u_3
  DeflRle6u_M DeflRle6u_1 DeflRle6u_2 DeflRle6u_3 DeflRle6u_4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require DeflSlow6_9p DeflSlow6_11p.   (* image-free wrap / pending facts of the flush steps and of fill_window, as D6U/DeflSlow6u_9 *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* deflate_rle's frame fits the shared call kit *)
Lemma rle_kf : DRLE_FR6u + 336 <= DRLE_FRAME6u.
Proof. unfold DRLE_FR6u, DRLE_FRAME6u. lia. Qed.
Lemma rle_k48 : DRLE_FR6u + 48 <= DRLE_FRAME6u.
Proof. unfold DRLE_FR6u, DRLE_FRAME6u. lia. Qed.
Lemma rle_fr0 : 0 < DRLE_FR6u.
Proof. unfold DRLE_FR6u. lia. Qed.

(* ------------------------------------------------------------------ *)
(* The scan's model facts                                              *)
(* ------------------------------------------------------------------ *)

Lemma rle_cmpk_bnd : forall n w prev scan sc ok, (0 < n)%nat -> rle_cmpk n w prev scan = (sc, ok) ->
  scan + 1 <= sc <= scan + Z.of_nat n.
Proof.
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
Proof.
  induction n as [|n IH]; intros k w prev str Ek Hk; [lia|].
  rewrite DeflRle6u_2.rle_cmp_loop_S.
  destruct (rle_cmpk 8 w prev (str + 2 + 8 * k)) as [sc ok] eqn:E.
  pose proof (rle_cmpk_bnd 8 w prev _ sc ok ltac:(lia) E) as B. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in B.
  destruct (ok && (sc <? str + 258))%bool eqn:C.
  - apply andb_prop in C. destruct C as [-> Clt]. apply Z.ltb_lt in Clt.
    pose proof (DeflRle6u_2.rle_cmpk_ok 8 _ _ _ _ E) as Esc. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Esc.
    replace sc with (str + 2 + 8 * (k + 1)) by lia.
    pose proof (IH (k + 1) w prev str ltac:(lia) ltac:(lia)) as B2. lia.
  - destruct ok.
    + pose proof (DeflRle6u_2.rle_cmpk_ok 8 _ _ _ _ E) as Esc. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Esc. lia.
    + lia.
Qed.

(* when the first three bytes match, r_ml is the scan's run capped by lookahead *)
Lemma r_ml_eq : forall X0, 3 <= ds_lookahead X0 -> 0 < ds_strstart X0 -> r_ok3 X0 = true ->
  r_ml X0 = (let sc := rle_cmp_loop 33 (ds_window X0) (arr_get (ds_window X0) (ds_strstart X0 - 1))
                                    (ds_strstart X0 + 2 + 8 * 0) (ds_strstart X0 + MAX_MATCH) in
             if ds_lookahead X0 <? sc - ds_strstart X0 then ds_lookahead X0 else sc - ds_strstart X0).
Proof.
  intros X0 Hl Hs Hok. unfold r_ml. rewrite Hok.
  replace (MIN_MATCH <=? ds_lookahead X0) with true by (symmetry; apply Z.leb_le; unfold MIN_MATCH; lia).
  replace (0 <? ds_strstart X0) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb].
  unfold r_ok3 in Hok. unfold r_scanv. cbv zeta.
  destruct (rle_cmpk 3 (ds_window X0) (arr_get (ds_window X0) (ds_strstart X0 - 1)) (ds_strstart X0 - 1)) as [sc3 ok3] eqn:E3.
  cbn [fst snd] in Hok |- *. subst ok3.
  pose proof (DeflRle6u_2.rle_cmpk_ok 3 _ _ _ _ E3) as Esc. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Esc.
  replace sc3 with (ds_strstart X0 + 2 + 8 * 0) by lia.
  set (L := rle_cmp_loop 33 _ _ _ _).
  replace (MAX_MATCH - (ds_strstart X0 + MAX_MATCH - L)) with (L - ds_strstart X0) by lia. reflexivity.
Qed.

(* r_rest in the two shapes the code takes: the literal with match_length 0, and the match of length mlc *)
Lemma r_rest_lit0 : forall X1, r_ml (set_match_length X1 0) = 0 ->
  r_rest X1 = r_bf (rlit_st (set_match_length X1 0))
                   (ds_sym_next (set_match_length X1 0) + 3 =? ds_sym_end (set_match_length X1 0)).
Proof.
  intros X1 H. unfold r_rest, r_scan_st. cbv zeta. rewrite H.
  replace (set_match_length (set_match_length X1 0) 0) with (set_match_length X1 0) by reflexivity.
  replace (MIN_MATCH <=? ds_match_length (set_match_length X1 0)) with false by reflexivity. reflexivity.
Qed.

Lemma r_rest_dist : forall X1 mlc, r_ml (set_match_length X1 0) = mlc -> MIN_MATCH <= mlc ->
  r_rest X1 = r_bf (rdist_st (set_match_length (set_match_length X1 0) mlc))
                   (ds_sym_next (set_match_length (set_match_length X1 0) mlc) + 3
                    =? ds_sym_end (set_match_length (set_match_length X1 0) mlc)).
Proof.
  intros X1 mlc H Hm. unfold r_rest, r_scan_st. cbv zeta. rewrite H.
  replace (MIN_MATCH <=? ds_match_length (set_match_length (set_match_length X1 0) mlc)) with true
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
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DRLE_FRAME6u DRLE_FR6u.
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis MEMSET : memset_run6u.
Hypothesis ADLER : adler32_run6u ROM.
Hypothesis TFBITS : tr_flush_bits_run6u.
Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
Hypothesis TFB : tr_flush_block_run6u FBSAFE.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DRLE_FRAME6u DRLE_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DRLE_FRAME6u DRLE_FR6u).

Let HL : ZRH6u DRLE_FRAME6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation HREGS := (DeflRle6u_1.HREGS S flush sp).
Local Abbreviation HREGS_via3 := (DeflRle6u_1.HREGS_via S flush sp).
Local Abbreviation LOC := (DeflRle6u_1.LOC S sp).
Local Abbreviation LOC_DI := (DeflRle6u_1.LOC_DI ROM mem S p zp ds flush ra sp HH).
Local Abbreviation head_blk := (DeflRle6u_1.head_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fillr_blk := (DeflRle6u_1.fillr_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation nofill_blk := (DeflRle6u_1.nofill_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation scan3_blk := (DeflRle6u_1.scan3_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation scan_loop := (DeflRle6u_2.scan_loop ROM mem S p zp ds flush ra sp HH).
Local Abbreviation mlen_blk := (DeflRle6u_2.mlen_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation rlit_blk := (DeflRle6u_3.rlit_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation rdist_blk := (DeflRle6u_3.rdist_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation rfba_blk := (DeflRle6u_3.rfba_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation rfbb_blk := (DeflRle6u_3.rfbb_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation rfbe_blk := (DeflRle6u_3.rfbe_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation rret0_blk := (DeflRle6u_4.rret0_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation rbrk_blk := (DeflRle6u_4.rbrk_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation rfina_blk := (DeflRle6u_4.rfina_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation rfin4e_blk := (DeflRle6u_4.rfin4e_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation rfin0e_blk := (DeflRle6u_4.rfin0e_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflRle6u_4.FRM sp).
Local Abbreviation FRM_keep := (DeflRle6u_4.FRM_keep ROM mem S p zp ds flush ra sp HH).
Local Abbreviation rpro_blk := (DeflRle6u_4.rpro_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation repi_blk := (DeflRle6u_4.repi_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation call_fb := (DeflCall6u.call_fb ROM mem S p zp ds flush ra sp DRLE_FRAME6u DRLE_FR6u HH rle_kf rle_fr0 MEMCPY MEMSET FBSAFE TFB).
Local Abbreviation call_fw := (DeflCall6u.call_fw ROM mem S p zp ds flush ra sp DRLE_FRAME6u DRLE_FR6u HH rle_kf rle_fr0 MEMCPY MEMSET ADLER).
Local Abbreviation call_fp := (FlushPend6u.call_fp ROM mem S p zp ds flush ra sp DRLE_FRAME6u DRLE_FR6u HH rle_k48 rle_fr0 MEMCPY TFBITS).
Local Abbreviation flush_ok := (flush_ok6 FBSAFE).
Local Abbreviation fb_bufp := (DeflSlow6_6_free.fb_bufp p).
Local Abbreviation fb_len := DeflSlow6_6_free.fb_len.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac hregs_via HRG Hfr := apply (HREGS_via3 _ _ _ HRG Hfr); reflexivity.

(* the caller's registers deflate_rle never touches (it saves and restores every s register): gp, tp *)
Definition KEEP (regs0 R : bvmap 5 word) : Prop := getr R 3 = getr regs0 3 /\ getr R 4 = getr regs0 4.

Lemma KEEP_via : forall regs0 R R' L,
  KEEP regs0 R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  reg_in 3%bv L = false -> reg_in 4%bv L = false -> KEEP regs0 R'.
Proof.
  intros regs0 R R' L (A3 & A4) Hfr E3 E4. unfold KEEP. rewrite (Hfr _ E3), (Hfr _ E4). split; assumption.
Qed.

Local Ltac keep_via HK Hfr := apply (KEEP_via _ _ _ _ HK Hfr); reflexivity.
Local Ltac retok := apply ret_ok_even; reflexivity.

Lemma avail_bound : forall m1 m X, DI m1 m X -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32.
Proof.
  intros m1 m X (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Eout & Hao & Hol)) & _).
  pose proof (wf_ao _ HWF). lia.
Qed.

Lemma di_sizes : forall m1 m X, DI m1 m X -> ds_w_size X = ws /\ ds_hash_size X = hs /\ ds_lit_bufsize X = lbs.
Proof. intros m1 m X (_ & _ & HS3). exact HS3. Qed.

Lemma HREGS_fbc : forall R R', HREGS R -> (forall r : reg, reg_in r TFB_CLOB6u = false -> getr R' r = getr R r) -> HREGS R'.
Proof. intros R R' H Hfr. hregs_via H Hfr. Qed.
Lemma HREGS_fp : forall R R', HREGS R -> (forall r : reg, reg_in r FP_CLOB6u = false -> getr R' r = getr R r) -> HREGS R'.
Proof. intros R R' H Hfr. hregs_via H Hfr. Qed.
Lemma HREGS_fw : forall R R', HREGS R -> (forall r : reg, reg_in r c_clob = false -> getr R' r = getr R r) -> HREGS R'.
Proof. intros R R' H Hfr. hregs_via H Hfr. Qed.

(* ------------------------------------------------------------------ *)
(* _tr_flush_block, and block_start := strstart + flush_pending       *)
(* ------------------------------------------------------------------ *)

Lemma call_fb_at : forall regs0 regs m1 m X (ra' : word) last,
  DI m1 m X -> KEEP regs0 regs -> ret_ok ra' -> flush_ok X last -> 0 <= last <= 1 ->
  getr regs 10 = zw S -> getr regs 11 = zw (fb_bufp X) -> getr regs 12 = zw (fb_len X) ->
  getr regs 13 = zw last -> getr regs 2 = zw SP -> getr regs 1 = ra' ->
  let buf := if 0 <=? ds_block_start X then Some (wrap32 (ds_block_start X)) else None in
  let len := wrap64 (ds_strstart X - ds_block_start X) in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_flush_block) : word) m s6u_rom) (mkst R ra' m' s6u_rom)
    /\ DI m1 m' (tr_flush_block X buf len last)
    /\ KEEP regs0 R
    /\ (forall r : reg, reg_in r TFB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs0 regs m1 m X ra' last HDI HK Hret HFO Hlast A10 A11 A12 A13 A2 A1 buf len.
  pose proof (di_sizes _ _ _ HDI) as (Ews & Ehs & Elbs). pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  unfold flush_ok6 in HFO. rewrite Elbs, Ews in HFO. fold buf len in HFO.
  destruct HFO as (Hsafe & HBI & Hsb & Hbs & Hstr & Hs31 & Hwb & _).
  assert (Elen : len = ds_strstart X - ds_block_start X) by (subst len; rewrite wrap64_mod; apply Z.mod_small; lia).
  assert (Hbuf : match buf with
                 | None => fb_bufp X = 0
                 | Some off => fb_bufp X = W + off /\ 0 <= off < 2 ^ 32 /\ (len <> 0 -> off + len <= 2 * ws)
                 end).
  { subst buf. unfold DeflSlow6_6_free.fb_bufp. destruct (Z.leb_spec 0 (ds_block_start X)).
    - replace (ds_block_start X <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      rewrite wrap32_mod, Z.mod_small by lia. split; [reflexivity|]. split; [lia|]. intros _. lia.
    - replace (ds_block_start X <? 0) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
  unfold DeflSlow6_6_free.fb_len in A12. fold len in A12.
  destruct (call_fb regs m1 m X ra' buf (fb_bufp X) len last
              HDI Hret Hsafe HBI Hlast ltac:(lia) Hwb Hbuf A10 A11 A12 A13 A2 A1)
    as (R2 & m2 & Hms2 & HDI2 & CE2 & Hfr2).
  exists R2, m2. split; [exact Hms2|]. split; [exact HDI2|]. split; [keep_via HK Hfr2 | exact Hfr2].
Qed.

Lemma fp_sequ : forall (PC RA : word),
  (PC = ((waddr! (AddrU.f_deflate_rle + 0x464)) : word) /\ RA = ((waddr! (AddrU.f_deflate_rle + 0x474)) : word))
  \/ (PC = ((waddr! (AddrU.f_deflate_rle + 0x550)) : word) /\ RA = ((waddr! (AddrU.f_deflate_rle + 0x560)) : word))
  \/ (PC = ((waddr! (AddrU.f_deflate_rle + 0x5bc)) : word) /\ RA = ((waddr! (AddrU.f_deflate_rle + 0x5cc)) : word)) ->
  forall regs0 regs m1 m X8,
  DI m1 m X8 -> HREGS regs -> KEEP regs0 regs ->
  0 <= ds_strstart X8 <= 2 * ws ->
  (let X9 := set_block_start X8 (ds_strstart X8) in
   BINV PBL X9 /\ ds_pending (tr_flush_bits X9) <= PBL
   /\ let X10 := tr_flush_bits X9 in
      0 <= ds_pending X10 < 2 ^ 31 /\ 0 <= ds_pending_out X10 /\ ds_pending_out X10 + fp_len X10 <= PBL
      /\ 0 <= cs_total_out (ds_strm X10) < 2 ^ 64) ->
  exists R M,
    msteps s6u_segs (mkst regs PC m s6u_rom) (mkst R RA M s6u_rom)
    /\ DI m1 M (let X10 := tr_flush_bits (set_block_start X8 (ds_strstart X8)) in
                if fp_len X10 =? 0 then X10 else fp_tail X10 (fp_len X10))
    /\ HREGS R /\ KEEP regs0 R.
Proof.
  intros PC RA HPC regs0 regs m1 m X8 HDI HRG HK Hstr (HBI & Hroom & Hpd & Hpo0 & Hpo1 & Htot).
  assert (HRA : ret_ok RA) by (destruct HPC as [[_ ->]|[[_ ->]|[_ ->]]]; retok).
  destruct (rfbb_blk PC RA regs m1 m X8 HPC HDI HRG Hstr) as (R1 & M1 & Hms1 & HDI1 & HRG1 & A10 & A1 & A2 & Hfr1).
  pose proof (avail_bound _ _ _ HDI1) as Hav9.
  pose proof (DeflSlow6_1_free.tr_flush_bits_nobits (set_block_start X8 (ds_strstart X8))) as En.
  unfold DeflSlow6_1_free.ds_nobits, DeflSlow6_1_free.ds_sizes, DeflSlow6_1_free.ds_io, DeflSlow6_1_free.cs_io in En.
  injection En as Ew Ep Eh Est Esz1 Esz2 Esz3 _ _.
  assert (Hav10 : 0 <= cs_avail_out (ds_strm (tr_flush_bits (set_block_start X8 (ds_strstart X8)))) < 2 ^ 32).
  { rewrite Est. exact Hav9. }
  pose proof (fp_len_equ (tr_flush_bits (set_block_start X8 (ds_strstart X8))) ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
  pose proof (di_sizes _ _ _ HDI1) as (Ews & Ehs & Elbs).
  destruct (call_fp R1 m1 M1 (set_block_start X8 (ds_strstart X8)) RA HDI1 A10 A2 A1 HRA
              ltac:(unfold FlushPend6u.fp_pre; cbv zeta; split; [exact HBI | repeat split; lia]))
    as (R2 & M2 & Hms2 & HDI2 & B2 & B1 & Hfr2).
  exists R2, M2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
  split; [rewrite DeflM.flush_pending_eq in HDI2; exact HDI2|].
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  split; [exact (HREGS_fp _ _ HRG1 Hfr2) | keep_via HK1 Hfr2].
Qed.

(* the loop's FLUSH_BLOCK(s, 0): +0x3fc -> loop head, or return need_more *)
Lemma from_fb : forall regs0 regs m1 m X,
  DI m1 m X -> HREGS regs -> KEEP regs0 regs -> getr regs 10 = zw (ds_strstart X) ->
  flush_ok X 0 ->
  exists R M,
    DI m1 M (fst (flush_block X 0)) /\ KEEP regs0 R
    /\ match snd (flush_block X 0) with
       | Some bs => msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x3f8)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x5e8)) : word) M s6u_rom)
                    /\ getr R 10 = zw (bs_code bs) /\ getr R 2 = zw SP
       | None => msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x3f8)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x8c)) : word) M s6u_rom)
                 /\ HREGS R
       end.
Proof.
  intros regs0 regs m1 m X HDI HRG HK Q10 HFO.
  pose proof (di_sizes _ _ _ HDI) as (Ews & Ehs & Elbs). pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof HFO as HFO'. unfold flush_ok6 in HFO'. rewrite Elbs, Ews in HFO'.
  destruct HFO' as (_ & _ & Hsb & Hbs & Hstr & Hs31 & _ & Hstr8 & HREST).
  destruct (rfba_blk regs m1 m X HDI HRG Q10 ltac:(lia) ltac:(lia)) as (R1 & Hms1 & HRG1 & A10 & A11 & A12 & A13 & A1 & A2 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  destruct (call_fb_at regs0 R1 m1 m X ((waddr! (AddrU.f_deflate_rle + 0x464)) : word) 0 HDI HK1 ltac:(retok) HFO ltac:(lia) A10 A11 A12 A13 A2 A1)
    as (R2 & m2 & Hms2 & HDI2 & HK2 & Hfr2).
  assert (HRG2 : HREGS R2) by exact (HREGS_fbc _ _ HRG1 Hfr2).
  rewrite flush_block_fst, flush_block_snd, flush_block_fst, flush_block_only_eq. cbv zeta.
  replace (negb (0 =? 0)) with false by reflexivity.
  revert Hstr8 HREST HDI2.
  generalize (tr_flush_block X (if 0 <=? ds_block_start X then Some (wrap32 (ds_block_start X)) else None) (wrap64 (ds_strstart X - ds_block_start X)) 0).
  intros X8 Hstr8 HREST HDI2.
  destruct (fp_sequ ((waddr! (AddrU.f_deflate_rle + 0x464)) : word) ((waddr! (AddrU.f_deflate_rle + 0x474)) : word) ltac:(left; split; reflexivity) regs0 R2 m1 m2 X8 HDI2 HRG2 HK2 Hstr8 HREST)
    as (R6 & m6 & Hms6 & HDI6 & HRG6 & HK6).
  cbv zeta in HDI6. revert HDI6. generalize (tr_flush_bits (set_block_start X8 (ds_strstart X8))); intros X10.
  generalize (if fp_len X10 =? 0 then X10 else fp_tail X10 (fp_len X10)); intros X11 HDI6.
  pose proof (avail_bound _ _ _ HDI6) as Hav11.
  destruct (rfbe_blk R6 m1 m6 X11 HDI6 HRG6 Hav11) as (R8 & Hms8 & HRG8 & Z10 & Hfr8).
  assert (HK8 : KEEP regs0 R8) by (keep_via HK6 Hfr8).
  exists R8, m6. split; [exact HDI6|]. split; [exact HK8|].
  unfold DeflSlow6_6_free.avail_pc in Hms8.
  revert Hms8. destruct (Z.eqb_spec (cs_avail_out (ds_strm X11)) 0) as [Hz|Hnz]; intros Hms8.
  - cbn [bs_code]. split; [| split; [exact (Z10 Hz) | destruct HRG8 as (_ & W2 & _); exact W2]].
    eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms6 | exact Hms8].
  - split; [| exact HRG8].
    eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms6 | exact Hms8].
Qed.

(* the tail's FLUSH_BLOCK(s, 1) and FLUSH_BLOCK(s, 0), from the _tr_flush_block call to +0x5d4 *)
Lemma from_fbt : forall regs0 regs m1 m X,
  DI m1 m X -> HREGS regs -> KEEP regs0 regs ->
  getr regs 10 = zw S -> getr regs 11 = zw (fb_bufp X) -> getr regs 12 = zw (fb_len X) ->
  getr regs 13 = zw 1 -> getr regs 1 = ((waddr! (AddrU.f_deflate_rle + 0x550)) : word) ->
  flush_ok X 1 ->
  0 <= ds_wrap X < 2 ^ 31 ->
  exists R M,
    DI m1 M (fst (flush_block X 1)) /\ KEEP regs0 R
    /\ msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_flush_block) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x5e8)) : word) M s6u_rom)
    /\ getr R 10 = zw (match snd (flush_block X 1) with
                       | Some bs => if negb (ds_pending (fst (flush_block X 1)) =? 0) || negb (ds_wrap (fst (flush_block X 1)) =? 0) then bs_code bs else 3
                       | None => 3 end)
    /\ getr R 2 = zw SP.
Proof.
  intros regs0 regs m1 m X HDI HRG HK A10 A11 A12 A13 A1 HFO.
  pose proof (di_sizes _ _ _ HDI) as (Ews & Ehs & Elbs). pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof HFO as HFO'. unfold flush_ok6 in HFO'. rewrite Elbs, Ews in HFO'.
  destruct HFO' as (_ & _ & Hsb & Hbs & Hstr & Hs31 & _ & Hstr8 & HREST).
  pose proof HRG as (P8 & P2 & _).
  destruct (call_fb_at regs0 regs m1 m X ((waddr! (AddrU.f_deflate_rle + 0x550)) : word) 1 HDI HK ltac:(retok) HFO ltac:(lia) A10 A11 A12 A13 P2 A1)
    as (R2 & m2 & Hms2 & HDI2 & HK2 & Hfr2).
  assert (HRG2 : HREGS R2) by exact (HREGS_fbc _ _ HRG Hfr2).
  rewrite flush_block_fst, flush_block_snd, flush_block_fst, flush_block_only_eq. cbv zeta.
  replace (negb (1 =? 0)) with true by reflexivity.
  (* zlib 1.4 (                 ; STATEMENT CHANGE as D6U/DeflFast6u_6.from_fbt): the 1.4 tail block (rfin4e_blk)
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
  destruct (fp_sequ ((waddr! (AddrU.f_deflate_rle + 0x550)) : word) ((waddr! (AddrU.f_deflate_rle + 0x560)) : word) ltac:(right; left; split; reflexivity) regs0 R2 m1 m2 X8 HDI2 HRG2 HK2 Hstr8 HREST)
    as (R6 & m6 & Hms6 & HDI6 & HRG6 & HK6).
  cbv zeta in HDI6. revert HDI6 W10 A10' Hp10. generalize (tr_flush_bits (set_block_start X8 (ds_strstart X8))); intros X10 HDI6 W10 A10' Hp10.
  assert (P11 : 0 <= ds_pending (if fp_len X10 =? 0 then X10 else fp_tail X10 (fp_len X10)) < 2 ^ 31).
  { destruct (Z.eqb_spec (fp_len X10) 0); [lia|]. rewrite DeflSlow6_9p.fptail_pending6p.
    destruct (DeflSlow6_6_free.fp_len_eq X10 ltac:(lia) ltac:(lia)) as (_ & Hl1 & Hl2). lia. }
  assert (W11 : ds_wrap (if fp_len X10 =? 0 then X10 else fp_tail X10 (fp_len X10)) = ds_wrap X).
  { destruct (_ =? 0); [exact W10 | rewrite DeflSlow6_9p.fptail_wrap6p; exact W10]. }
  revert HDI6 P11 W11.
  generalize (if fp_len X10 =? 0 then X10 else fp_tail X10 (fp_len X10)); intros X11 HDI6 P11 W11.
  pose proof (avail_bound _ _ _ HDI6) as Hav11.
  destruct (rfin4e_blk R6 m1 m6 X11 HDI6 HRG6 Hav11 P11 ltac:(rewrite W11; exact Hwr)) as (R8 & Hms8 & HRG8 & Z10 & Hfr8).
  assert (HK8 : KEEP regs0 R8) by (keep_via HK6 Hfr8).
  exists R8, m6. split; [exact HDI6|]. split; [exact HK8|].
  split; [eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms6 | exact Hms8]|].
  split; [| destruct HRG8 as (_ & W2 & _); exact W2].
  rewrite Z10.
  destruct (cs_avail_out (ds_strm X11) =? 0); destruct (ds_pending X11 =? 0); destruct (ds_wrap X11 =? 0); reflexivity.
Qed.

Lemma from_fin : forall regs0 regs m1 m X,
  DI m1 m X -> HREGS regs -> KEEP regs0 regs ->
  getr regs 10 = zw S -> getr regs 11 = zw (fb_bufp X) -> getr regs 12 = zw (fb_len X) ->
  getr regs 13 = zw 0 -> getr regs 1 = ((waddr! (AddrU.f_deflate_rle + 0x5bc)) : word) ->
  flush_ok X 0 ->
  exists R M,
    DI m1 M (fst (flush_block X 0)) /\ KEEP regs0 R
    /\ msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_flush_block) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x5e8)) : word) M s6u_rom)
    /\ getr R 10 = zw (match snd (flush_block X 0) with Some bs => bs_code bs | None => 1 end)
    /\ getr R 2 = zw SP.
Proof.
  intros regs0 regs m1 m X HDI HRG HK A10 A11 A12 A13 A1 HFO.
  pose proof (di_sizes _ _ _ HDI) as (Ews & Ehs & Elbs). pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof HFO as HFO'. unfold flush_ok6 in HFO'. rewrite Elbs, Ews in HFO'.
  destruct HFO' as (_ & _ & Hsb & Hbs & Hstr & Hs31 & _ & Hstr8 & HREST).
  pose proof HRG as (P8 & P2 & _).
  destruct (call_fb_at regs0 regs m1 m X ((waddr! (AddrU.f_deflate_rle + 0x5bc)) : word) 0 HDI HK ltac:(retok) HFO ltac:(lia) A10 A11 A12 A13 P2 A1)
    as (R2 & m2 & Hms2 & HDI2 & HK2 & Hfr2).
  assert (HRG2 : HREGS R2) by exact (HREGS_fbc _ _ HRG Hfr2).
  rewrite flush_block_fst, flush_block_snd, flush_block_fst, flush_block_only_eq. cbv zeta.
  replace (negb (0 =? 0)) with false by reflexivity.
  revert Hstr8 HREST HDI2.
  generalize (tr_flush_block X (if 0 <=? ds_block_start X then Some (wrap32 (ds_block_start X)) else None) (wrap64 (ds_strstart X - ds_block_start X)) 0).
  intros X8 Hstr8 HREST HDI2.
  destruct (fp_sequ ((waddr! (AddrU.f_deflate_rle + 0x5bc)) : word) ((waddr! (AddrU.f_deflate_rle + 0x5cc)) : word) ltac:(right; right; split; reflexivity) regs0 R2 m1 m2 X8 HDI2 HRG2 HK2 Hstr8 HREST)
    as (R6 & m6 & Hms6 & HDI6 & HRG6 & HK6).
  cbv zeta in HDI6. revert HDI6. generalize (tr_flush_bits (set_block_start X8 (ds_strstart X8))); intros X10.
  generalize (if fp_len X10 =? 0 then X10 else fp_tail X10 (fp_len X10)); intros X11 HDI6.
  pose proof (avail_bound _ _ _ HDI6) as Hav11.
  destruct (rfin0e_blk R6 m1 m6 X11 HDI6 HRG6 Hav11) as (R8 & Hms8 & HRG8 & Z10 & Hfr8).
  assert (HK8 : KEEP regs0 R8) by (keep_via HK6 Hfr8).
  exists R8, m6. split; [exact HDI6|]. split; [exact HK8|].
  split; [eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms6 | exact Hms8]|].
  split; [| destruct HRG8 as (_ & W2 & _); exact W2].
  rewrite Z10. destruct (cs_avail_out (ds_strm X11) =? 0); reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* One iteration                                                       *)
(* ------------------------------------------------------------------ *)

Definition EXITS (regs : bvmap 5 word) (pc : word) (m : word -> option byte)
           (R : bvmap 5 word) (M : word -> option byte) (r : deflate_state * loop_out) : Prop :=
  match snd r with
  | LCont => HREGS R /\ msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x8c)) : word) M s6u_rom)
  | LBreak => HREGS R /\ msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x498)) : word) M s6u_rom)
  | LRet bs => getr R 10 = zw (bs_code bs) /\ getr R 2 = zw SP
               /\ msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x5e8)) : word) M s6u_rom)
  end.

Lemma EXITS_pre : forall regs regs' (pc pc' : word) m m' R M r,
  msteps s6u_segs (mkst regs pc m s6u_rom) (mkst regs' pc' m' s6u_rom) ->
  EXITS regs' pc' m' R M r -> EXITS regs pc m R M r.
Proof.
  intros regs regs' pc pc' m m' R M [X o] Hms HE. unfold EXITS in *. cbn [fst snd] in *.
  destruct o as [| |bs].
  - destruct HE as (A & B). split; [exact A | eapply msteps_trans; [exact Hms | exact B]].
  - destruct HE as (A & B). split; [exact A | eapply msteps_trans; [exact Hms | exact B]].
  - destruct HE as (A & A' & B). split; [exact A|]. split; [exact A' | eapply msteps_trans; [exact Hms | exact B]].
Qed.

(* after a tally: the symbol buffer full -> the loop's flush; else the loop head *)
Lemma from_bf : forall regs0 regs m1 m (X' : deflate_state) (b : bool),
  DI m1 m X' -> HREGS regs -> KEEP regs0 regs -> getr regs 10 = zw (ds_strstart X') ->
  (b = true -> flush_ok X' 0) ->
  exists R M, DI m1 M (fst (r_bf X' b)) /\ KEEP regs0 R
    /\ EXITS regs (if b then ((waddr! (AddrU.f_deflate_rle + 0x3f8)) : word) else ((waddr! (AddrU.f_deflate_rle + 0x8c)) : word)) m R M (r_bf X' b).
Proof.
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

(* the literal tally from +0x308 *)
Lemma from_lit : forall regs0 regs m1 m X,
  DI m1 m X -> HREGS regs -> KEEP regs0 regs ->
  0 <= ds_strstart X -> 1 <= ds_lookahead X -> ds_strstart X + ds_lookahead X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (ds_sym_next X + 3 = ds_sym_end X -> flush_ok (rlit_st X) 0) ->
  exists R M, DI m1 M (fst (r_bf (rlit_st X) (ds_sym_next X + 3 =? ds_sym_end X))) /\ KEEP regs0 R
    /\ EXITS regs ((waddr! (AddrU.f_deflate_rle + 0x304)) : word) m R M (r_bf (rlit_st X) (ds_sym_next X + 3 =? ds_sym_end X)).
Proof.
  intros regs0 regs m1 m X HDI HRG HK Hs0 Hl1 Hsl Hsn0 Hsn3 Hse Hwb Hfc HFB.
  destruct (rlit_blk regs m1 m X HDI HRG Hs0 Hl1 Hsl Hsn0 Hsn3 Hse Hwb Hfc) as (R1 & M1 & Hms1 & HDI1 & HRG1 & A10 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  assert (Q10 : getr R1 10 = zw (ds_strstart (rlit_st X))) by (rewrite A10; reflexivity).
  destruct (from_bf regs0 R1 m1 M1 (rlit_st X) (ds_sym_next X + 3 =? ds_sym_end X) HDI1 HRG1 HK1 Q10
              ltac:(intros Hb; apply HFB; apply Z.eqb_eq; exact Hb)) as (R & M & HDI' & HK' & HX).
  exists R, M. split; [exact HDI'|]. split; [exact HK'|].
  refine (EXITS_pre _ _ _ _ _ _ _ _ _ _ HX). unfold DeflRle6u_3.rlit_pc in Hms1.
  destruct (ds_sym_next X + 3 =? ds_sym_end X); exact Hms1.
Qed.

(* the match tally from +0x1d8 *)
Lemma from_dist : forall regs0 regs m1 m X,
  DI m1 m X -> HREGS regs -> KEEP regs0 regs -> LOC m -> getr regs 11 = zw (ds_match_length X) ->
  3 <= ds_match_length X <= 258 -> ds_match_length X <= ds_lookahead X <= 2 * ws -> 0 <= ds_strstart X ->
  ds_strstart X + ds_lookahead X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 65536) ->
  (ds_sym_next X + 3 = ds_sym_end X -> flush_ok (rdist_st X) 0) ->
  exists R M, DI m1 M (fst (r_bf (rdist_st X) (ds_sym_next X + 3 =? ds_sym_end X))) /\ KEEP regs0 R
    /\ EXITS regs ((waddr! (AddrU.f_deflate_rle + 0x1d8)) : word) m R M (r_bf (rdist_st X) (ds_sym_next X + 3 =? ds_sym_end X)).
Proof.
  intros regs0 regs m1 m X HDI HRG HK HLC Q11 Hml Hlk Hs0 Hsl Hsn0 Hsn3 Hse Hfc Hfd HFB.
  destruct (rdist_blk regs m1 m X HDI HRG HLC Q11 Hml Hlk Hs0 Hsl Hsn0 Hsn3 Hse Hfc Hfd) as (R1 & M1 & Hms1 & HDI1 & HRG1 & A10 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  assert (Q10 : getr R1 10 = zw (ds_strstart (rdist_st X))) by (rewrite A10; reflexivity).
  destruct (from_bf regs0 R1 m1 M1 (rdist_st X) (ds_sym_next X + 3 =? ds_sym_end X) HDI1 HRG1 HK1 Q10
              ltac:(intros Hb; apply HFB; apply Z.eqb_eq; exact Hb)) as (R & M & HDI' & HK' & HX).
  exists R, M. split; [exact HDI'|]. split; [exact HK'|].
  refine (EXITS_pre _ _ _ _ _ _ _ _ _ _ HX). unfold DeflRle6u_3.rdist_pc in Hms1.
  destruct (ds_sym_next X + 3 =? ds_sym_end X); exact Hms1.
Qed.

(* the dispatch after the fill, from +0x308 (literal with match_length 0) or +0xcc (the scan) *)
Lemma from_post : forall regs0 regs m1 m X1,
  DI m1 m (set_match_length X1 0) -> HREGS regs -> KEEP regs0 regs -> LOC m1 -> rrest_ok FBSAFE ws X1 ->
  getr regs 10 = zw (ds_lookahead X1) -> (3 <= ds_lookahead X1 -> ds_strstart X1 <> 0 -> getr regs 11 = zw (ds_strstart X1)) ->
  exists R M, DI m1 M (fst (r_rest X1)) /\ KEEP regs0 R
    /\ EXITS regs (if (ds_lookahead X1 <? 3) || (ds_strstart X1 =? 0) then ((waddr! (AddrU.f_deflate_rle + 0x304)) : word)
                   else ((waddr! (AddrU.f_deflate_rle + 0xcc)) : word)) m R M (r_rest X1).
Proof.
  intros regs0 regs m1 m X1 HDI HRG HK HL1 RR Q10 Q11.
  destruct RR as (Hs0 & Hl1 & Hsl & H258 & Hsn0 & Hsn3 & Hse & Hwb & Hfc & Hfd & HFB). cbv zeta in HFB.
  pose proof (di_sizes _ _ _ HDI) as (Ews & Ehs & Elbs). dsred in Ews. dsred in Ehs. dsred in Elbs.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  (* the projections of the state after match_length := 0, as equations lia can use *)
  assert (EX0 : ds_strstart (set_match_length X1 0) = ds_strstart X1 /\ ds_lookahead (set_match_length X1 0) = ds_lookahead X1
                /\ ds_sym_next (set_match_length X1 0) = ds_sym_next X1 /\ ds_sym_end (set_match_length X1 0) = ds_sym_end X1
                /\ ds_match_length (set_match_length X1 0) = 0) by (dsred; repeat split).
  destruct EX0 as (EX0s & EX0l & EX0n & EX0e & EX0m).
  (* the literal with match_length 0 *)
  assert (LIT0 : forall R0 pc, msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R0 ((waddr! (AddrU.f_deflate_rle + 0x304)) : word) m s6u_rom) ->
            HREGS R0 -> KEEP regs0 R0 -> r_ml (set_match_length X1 0) = 0 ->
            exists R M, DI m1 M (fst (r_rest X1)) /\ KEEP regs0 R /\ EXITS regs pc m R M (r_rest X1)).
  { intros R0 pc Hms0 HRG0 HK0 Ez.
    rewrite (r_rest_lit0 X1 Ez).
    assert (Es2 : r_scan_st X1 = set_match_length X1 0) by (unfold r_scan_st; rewrite Ez; reflexivity).
    rewrite Es2 in HFB. rewrite EX0m in HFB. change (MIN_MATCH <=? 0) with false in HFB. cbv iota in HFB.
    destruct (from_lit regs0 R0 m1 m (set_match_length X1 0) HDI HRG0 HK0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) Hwb Hfc HFB) as (R & M & A & B & C).
    exists R, M. split; [exact A|]. split; [exact B|]. exact (EXITS_pre _ _ _ _ _ _ _ _ _ Hms0 C). }
  destruct ((ds_lookahead X1 <? 3) || (ds_strstart X1 =? 0))%bool eqn:Elit.
  - (* no scan: r_ml = 0 *)
    apply LIT0 with (R0 := regs); [apply mst_refl | exact HRG | exact HK|].
    unfold r_ml. rewrite EX0l, EX0s.
    apply Bool.orb_true_iff in Elit. destruct Elit as [E|E].
    + apply Z.ltb_lt in E. replace (MIN_MATCH <=? ds_lookahead X1) with false by (symmetry; apply Z.leb_gt; unfold MIN_MATCH; lia). reflexivity.
    + apply Z.eqb_eq in E. rewrite E. destruct (MIN_MATCH <=? ds_lookahead X1); reflexivity.
  - apply Bool.orb_false_iff in Elit. destruct Elit as [E3 E0]. apply Z.ltb_ge in E3. apply Z.eqb_neq in E0.
    pose proof (Q11 E3 E0) as A11.
    assert (Hs1 : 1 <= ds_strstart (set_match_length X1 0)) by lia.
    assert (HD258 : ds_strstart (set_match_length X1 0) + MAX_MATCH < 2 * ws) by (rewrite EX0s; apply H258; [unfold MIN_MATCH; lia | lia]).
    destruct (scan3_blk regs m1 m (set_match_length X1 0) HDI HRG A11 Hs1 HD258 Hwb) as (R1 & Hms1 & HRG1 & HOK & Hfr1).
    assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
    unfold DeflRle6u_1.scan3_pc in Hms1.
    revert Hms1 HOK. destruct (r_ok3 (set_match_length X1 0)) eqn:Eok; intros Hms1 HOK.
    + (* the run: scan loop, run length, match tally *)
      destruct (HOK eq_refl) as (B11 & B12 & B13 & B14).
      assert (Hpv : 0 <= arr_get (ds_window (set_match_length X1 0)) (ds_strstart (set_match_length X1 0) - 1) < 256)
        by (apply Hwb; lia).
      destruct (scan_loop 32 R1 m1 m (set_match_length X1 0) _ 0 HDI HRG1 ltac:(reflexivity) ltac:(lia) Hs1 HD258 Hpv Hwb B11 B12 B13
                  ltac:(rewrite B14; reflexivity)) as (R2 & Hms2 & HRG2 & C12 & C16 & Hfr2).
      assert (HK2 : KEEP regs0 R2) by (keep_via HK1 Hfr2).
      pose proof (rle_loop_bnd 32 0 (ds_window (set_match_length X1 0))
                    (arr_get (ds_window (set_match_length X1 0)) (ds_strstart (set_match_length X1 0) - 1))
                    (ds_strstart (set_match_length X1 0)) ltac:(reflexivity) ltac:(lia)) as Hscb.
      unfold MAX_MATCH in C16.
      revert C16 Hscb.
      remember (rle_cmp_loop 33 (ds_window (set_match_length X1 0))
                  (arr_get (ds_window (set_match_length X1 0)) (ds_strstart (set_match_length X1 0) - 1))
                  (ds_strstart (set_match_length X1 0) + 2 + 8 * 0) (ds_strstart (set_match_length X1 0) + 258)) as sc eqn:Esc.
      intros C16 Hscb.
      assert (C10 : getr R2 10 = zw (ds_lookahead (set_match_length X1 0))).
      { rewrite (Hfr2 10%bv eq_refl), (Hfr1 10%bv eq_refl). rewrite EX0l. exact Q10. }
      destruct (mlen_blk R2 m1 m (set_match_length X1 0) sc HDI HRG2 C16 C12 C10 ltac:(lia) ltac:(unfold MAX_MATCH in HD258; lia)
                  ltac:(lia) ltac:(lia)) as (R3 & M3 & Hms3 & HDI3 & HRG3 & D11 & Hfr3).
      assert (HK3 : KEEP regs0 R3) by (keep_via HK2 Hfr3).
      revert HDI3 D11.
      remember (if ds_lookahead (set_match_length X1 0) <? sc - ds_strstart (set_match_length X1 0)
                then ds_lookahead (set_match_length X1 0) else sc - ds_strstart (set_match_length X1 0)) as mlc eqn:Emlc.
      intros HDI3 D11.
      assert (Eml : r_ml (set_match_length X1 0) = mlc).
      { rewrite (r_ml_eq (set_match_length X1 0) ltac:(lia) ltac:(lia) Eok). cbv zeta. unfold MAX_MATCH. rewrite <- Esc.
        symmetry. exact Emlc. }
      assert (Hmlc : 3 <= mlc <= 258 /\ mlc <= ds_lookahead X1).
      { rewrite Emlc. destruct (Z.ltb_spec (ds_lookahead (set_match_length X1 0)) (sc - ds_strstart (set_match_length X1 0))); lia. }
      rewrite (r_rest_dist X1 mlc Eml ltac:(unfold MIN_MATCH; lia)).
      assert (Es2 : r_scan_st X1 = set_match_length (set_match_length X1 0) mlc) by (unfold r_scan_st; rewrite Eml; reflexivity).
      rewrite Es2 in HFB.
      assert (EX2 : ds_strstart (set_match_length (set_match_length X1 0) mlc) = ds_strstart X1
                    /\ ds_lookahead (set_match_length (set_match_length X1 0) mlc) = ds_lookahead X1
                    /\ ds_sym_next (set_match_length (set_match_length X1 0) mlc) = ds_sym_next X1
                    /\ ds_sym_end (set_match_length (set_match_length X1 0) mlc) = ds_sym_end X1
                    /\ ds_match_length (set_match_length (set_match_length X1 0) mlc) = mlc) by (dsred; repeat split).
      destruct EX2 as (EX2s & EX2l & EX2n & EX2e & EX2m).
      rewrite EX2m in HFB. replace (MIN_MATCH <=? mlc) with true in HFB by (symmetry; apply Z.leb_le; unfold MIN_MATCH; lia).
      cbv iota in HFB.
      destruct (from_dist regs0 R3 m1 M3 (set_match_length (set_match_length X1 0) mlc) HDI3 HRG3 HK3 (LOC_DI _ _ _ HL1 HDI3)
                  ltac:(rewrite D11, EX2m; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  Hfc Hfd HFB) as (R & M & A & B & C).
      exists R, M. split; [exact A|]. split; [exact B|].
      refine (EXITS_pre _ _ _ _ _ _ _ _ _ _ C).
      eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms3].
    + (* the first three bytes differ: the literal, match_length 0 *)
      apply LIT0 with (R0 := R1); [exact Hms1 | exact HRG1 | exact HK1|].
      unfold r_ml. rewrite Eok. destruct ((MIN_MATCH <=? ds_lookahead (set_match_length X1 0)) && (0 <? ds_strstart (set_match_length X1 0))); reflexivity.
Qed.

(*     (4) (             ): trip's Qed (2.97 s u) split; its two branches are named lemmas, trip dispatches *)
(*     (        ): reduce the pair projections before fill_window in trip_lo / trip_hi's conversions (their Qeds were
   the kernel unfolding fill_window first: 3.0-3.6 s); reset after trip_hi *)
Local Strategy expand [fst snd].
Lemma trip_lo : forall regs0 regs m1 m X,
  DI m1 m X -> HREGS regs -> KEEP regs0 regs -> LOC m1 -> rstep_ok FBSAFE ws hs X flush -> ds_lookahead X <= 258 ->
  exists R M, DI m1 M (fst (r_body X flush)) /\ KEEP regs0 R
    /\ EXITS regs ((waddr! (AddrU.f_deflate_rle + 0x8c)) : word) m R M (r_body X flush).
Proof.
  intros regs0 regs m1 m X HDI HRG HK HL1 (Hlk0 & Hfw & Hlk1 & Hst1 & HREST) Hlo.
  destruct (head_blk regs m1 m X HDI HRG Hlk0) as (R1 & Hms1 & HRG1 & HLO & HHI & A2 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  unfold DeflRle6u_1.head_pc in Hms1. unfold r_body.
  revert Hms1. destruct (Z.leb_spec (ds_lookahead X) 258) as [Hlo'|Hhi']; intros Hms1; [clear Hlo' | exfalso; lia].
  rewrite (r_fill_lo X flush ltac:(unfold MAX_MATCH; lia)) in Hlk1, Hst1, HREST |- *. cbn [fst snd] in Hlk1, Hst1, HREST |- *.
    destruct (HLO Hlo) as [B10 B1]. destruct (Hfw ltac:(unfold MAX_MATCH; lia)) as (Hfwf & Hwrap & HBS).
    destruct (call_fw R1 m1 m X ((waddr! (AddrU.f_deflate_rle + 0x9c)) : word) HDI ltac:(retok) HBS Hfwf
                ltac:(rewrite MIN_LOOKAHEAD_eq; lia) Hwrap B1 A2 B10)
      as (R2 & M2 & Hms2 & HDI2 & _ & _ & C2 & _ & Hfr2).
    assert (HK2 : KEEP regs0 R2) by (keep_via HK1 Hfr2).
    assert (HRG2 : HREGS R2) by exact (HREGS_fw R1 R2 HRG1 Hfr2).
    revert Hlk1 Hst1 HREST HDI2. generalize (fill_window X). intros X1 Hlk1 Hst1 HREST HDI2.
    destruct (fillr_blk R2 m1 M2 X1 HDI2 HRG2 Hlk1 ltac:(pose proof (DeflSlow6_1_free.wf_wsz _ HWF); lia))
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & Q10 & Q11 & Hfr3).
    assert (HK3 : KEEP regs0 R3) by (keep_via HK2 Hfr3).
    assert (Hms13 : forall pc, msteps s6u_segs (mkst R2 ((waddr! (AddrU.f_deflate_rle + 0x9c)) : word) M2 s6u_rom) (mkst R3 pc M3 s6u_rom) ->
                    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x8c)) : word) m s6u_rom) (mkst R3 pc M3 s6u_rom)).
    { intros pc H. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact H]. }
    unfold DeflRle6u_1.fillr_pc, DeflRle6u_1.fillr_st in Hms3, HDI3. unfold MAX_MATCH in HREST |- *.
    revert Hms3 HDI3 HREST Q11.
    destruct ((ds_lookahead X1 <=? 258) && (flush =? 0))%bool eqn:Enm; intros Hms3 HDI3 HREST Q11;
      cbn [orb fst snd] in Hms3, HDI3, HREST, Q11 |- *.
    + destruct (rret0_blk R3 M3 HRG3) as (R4 & Hms4 & HRG4 & Z10 & Hfr4).
      exists R4, M3. split; [exact HDI3|]. split; [keep_via HK3 Hfr4|].
      unfold EXITS. cbn [snd bs_code]. split; [exact Z10|]. split; [destruct HRG4 as (_ & W2 & _); exact W2|].
      eapply msteps_trans; [apply Hms13; exact Hms3 | exact Hms4].
    + revert Hms3 HDI3 HREST. destruct (Z.eqb_spec (ds_lookahead X1) 0) as [L0|L0]; intros Hms3 HDI3 HREST;
        cbn [orb] in Hms3, HDI3, HREST |- *.
      * exists R3, M3. split; [exact HDI3|]. split; [exact HK3|].
        unfold EXITS. cbn [snd]. split; [exact HRG3 | apply Hms13; exact Hms3].
      * destruct (from_post regs0 R3 m1 M3 X1 HDI3 HRG3 HK3 HL1 (HREST eq_refl) Q10
                    ltac:(intros E3 E0; apply Q11; [exact E3 | exact E0 | reflexivity]))
          as (R' & M & A & B & C).
        exists R', M. split; [exact A|]. split; [exact B|].
        exact (EXITS_pre _ _ _ _ _ _ _ _ _ ltac:(apply Hms13; exact Hms3) C).
Qed.

Lemma trip_hi : forall regs0 regs m1 m X,
  DI m1 m X -> HREGS regs -> KEEP regs0 regs -> LOC m1 -> rstep_ok FBSAFE ws hs X flush -> 258 < ds_lookahead X ->
  exists R M, DI m1 M (fst (r_body X flush)) /\ KEEP regs0 R
    /\ EXITS regs ((waddr! (AddrU.f_deflate_rle + 0x8c)) : word) m R M (r_body X flush).
Proof.
  intros regs0 regs m1 m X HDI HRG HK HL1 (Hlk0 & Hfw & Hlk1 & Hst1 & HREST) Hhi.
  destruct (head_blk regs m1 m X HDI HRG Hlk0) as (R1 & Hms1 & HRG1 & HLO & HHI & A2 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  unfold DeflRle6u_1.head_pc in Hms1. unfold r_body.
  revert Hms1. destruct (Z.leb_spec (ds_lookahead X) 258) as [Hlo'|Hhi']; intros Hms1; [exfalso; lia | clear Hhi'].
  rewrite (r_fill_hi X flush ltac:(unfold MAX_MATCH; lia)) in Hlk1, Hst1, HREST |- *. cbn [fst snd] in Hlk1, Hst1, HREST |- *.
    pose proof (HHI ltac:(lia)) as B10.
    destruct (nofill_blk R1 m1 m X HDI HRG1 ltac:(pose proof (DeflSlow6_1_free.wf_wsz _ HWF); lia)) as (R2 & M2 & Hms2 & HDI2 & HRG2 & A11 & Hfr2).
    assert (HK2 : KEEP regs0 R2) by (keep_via HK1 Hfr2).
    destruct (from_post regs0 R2 m1 M2 X HDI2 HRG2 HK2 HL1 (HREST eq_refl) ltac:(rewrite (Hfr2 10%bv eq_refl); exact B10)
                ltac:(intros _ _; exact A11)) as (R' & M & A & B & C).
    exists R', M. split; [exact A|]. split; [exact B|].
    refine (EXITS_pre _ _ _ _ _ _ _ _ _ _ C).
    eapply msteps_trans; [exact Hms1|]. unfold DeflRle6u_1.nofill_pc in Hms2.
    replace (ds_lookahead X <? 3) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb]. exact Hms2.
Qed.

Local Strategy transparent [fst snd].   (*     (        ): back to the default level *)

Lemma trip : forall regs0 regs m1 m X,
  DI m1 m X -> HREGS regs -> KEEP regs0 regs -> LOC m1 -> rstep_ok FBSAFE ws hs X flush ->
  exists R M, DI m1 M (fst (r_body X flush)) /\ KEEP regs0 R
    /\ EXITS regs ((waddr! (AddrU.f_deflate_rle + 0x8c)) : word) m R M (r_body X flush).
Proof.
  intros regs0 regs m1 m X HDI HRG HK HL1 HTO.
  destruct (Z.leb_spec (ds_lookahead X) 258) as [Hlo|Hhi];
    [exact (trip_lo regs0 regs m1 m X HDI HRG HK HL1 HTO Hlo) | exact (trip_hi regs0 regs m1 m X HDI HRG HK HL1 HTO Hhi)].
Qed.

(* ------------------------------------------------------------------ *)
(* The loop and the tail                                               *)
(* ------------------------------------------------------------------ *)

(* the wrapper at the loop's break, for the 1.4 tail block (                 ; as D6U/DeflHuff6u_3.hbrk_wrap): the
   break comes out of the fill, where rstep_ok gives rb_wrap, and fill_window keeps wrap *)
Lemma r_bf_nb : forall s b, snd (r_bf s b) <> LBreak.
Proof. intros s [|]; unfold r_bf; [destruct (snd (flush_block s 0))|]; cbn [snd]; discriminate. Qed.
Lemma r_rest_nb : forall s, snd (r_rest s) <> LBreak.
Proof. intros s. unfold r_rest. cbv zeta. destruct (MIN_MATCH <=? _); apply r_bf_nb. Qed.
Lemma rbrk_wrap : forall FB w0 h0 X fl, rstep_ok FB w0 h0 X fl -> snd (r_body X fl) = LBreak ->
  0 <= ds_wrap (fst (r_body X fl)) < 2 ^ 31.
Proof.
  intros FB w0 h0 X fl (Hlk0 & Hfw & _) H. unfold r_body in H |- *.
  destruct (Z_le_gt_dec (ds_lookahead X) MAX_MATCH) as [LE|GT].
  - rewrite (r_fill_lo X fl LE) in H |- *. cbn [fst snd] in H |- *. revert H.
    destruct ((ds_lookahead (fill_window X) <=? MAX_MATCH) && (fl =? 0)); cbn [fst snd]; [intros H; discriminate H|].
    destruct (ds_lookahead (fill_window X) =? 0); cbn [fst snd]; intros H.
    + rewrite DeflSlow6_11p.fill_wrap.
      destruct (RbWrap6u.rb_wrap_cases _ (proj1 (proj2 (Hfw LE)))) as [W|[W|W]]; rewrite W; lia.
    + exfalso. exact (r_rest_nb _ H).
  - rewrite (r_fill_hi X fl ltac:(lia)) in H. cbn [fst snd] in H. exfalso. exact (r_rest_nb _ H).
Qed.

Definition LEXIT (regs : bvmap 5 word) (pc : word) (m : word -> option byte)
           (R : bvmap 5 word) (M : word -> option byte) (r : deflate_state * option block_state) : Prop :=
  match snd r with
  | None => HREGS R /\ 0 <= ds_wrap (fst r) < 2 ^ 31
            /\ msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x498)) : word) M s6u_rom)
  | Some bs => getr R 10 = zw (bs_code bs) /\ getr R 2 = zw SP
               /\ msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x5e8)) : word) M s6u_rom)
  end.

Lemma loop_run : forall n regs0 regs m1 m X,
  DI m1 m X -> HREGS regs -> KEEP regs0 regs -> LOC m1 -> rloop_ok FBSAFE ws hs n X flush ->
  exists R M, DI m1 M (fst (deflate_rle_loop n X flush)) /\ KEEP regs0 R
    /\ LEXIT regs ((waddr! (AddrU.f_deflate_rle + 0x8c)) : word) m R M (deflate_rle_loop n X flush).
Proof.
  induction n as [|n IH]; intros regs0 regs m1 m X HDI HRG HK HL1 HLO; [destruct HLO|].
  rewrite rloop_ok_S in HLO. destruct HLO as [HTO HLO]. rewrite rloop_step.
  destruct (trip regs0 regs m1 m X HDI HRG HK HL1 HTO) as (R1 & M1 & HDI1 & HK1 & HX1).
  (* 1.4 (      ): the break's wrapper range goes to the tail (LEXIT's new conjunct; STATEMENT CHANGE) *)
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
  DI m1 m X -> HREGS regs -> KEEP regs0 regs -> 0 <= ds_wrap X < 2 ^ 31 -> htail_ok FBSAFE X flush ->
  exists R M, DI m1 M (fst (deflate_tail (set_insert X 0) flush)) /\ KEEP regs0 R
    /\ msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x498)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x5e8)) : word) M s6u_rom)
    /\ getr R 10 = zw (bs_code (snd (deflate_tail (set_insert X 0) flush))) /\ getr R 2 = zw SP.
Proof.
  intros regs0 regs m1 m X HDI HRG HK HWX HT. unfold htail_ok in HT. cbv zeta in HT.
  destruct HT as (Hstr & Hbs & Hsn & HFIN & HFBT).
  destruct (rbrk_blk regs m1 m X HDI HRG Hstr Hbs) as (R1 & M1 & Hms1 & HDI1 & HRG1 & Hfin & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  unfold DeflRle6u_4.rbrk_pc in Hms1.
  revert Hms1. destruct (Z.eqb_spec flush 4) as [F4|F4]; intros Hms1.
  - rewrite (htail_fin (set_insert X 0) flush F4).
    destruct (Hfin F4) as (A10 & A11 & A12 & A13 & A1).
    destruct (from_fbt regs0 R1 m1 M1 (set_insert X 0) HDI1 HRG1 HK1 A10 A11 A12 A13 A1 (HFIN F4) HWX)
      as (R & M & HDI' & HK' & Hms' & B10 & B2).
    revert HDI' B10. generalize (flush_block (set_insert X 0) 1). intros [X9 o] HDI' B10. cbn [fst snd] in HDI', B10 |- *.
    exists R, M. split; [exact HDI'|]. split; [exact HK'|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms']|].
    split; [| exact B2].
    destruct o as [bs|]; [revert B10; destruct (negb _ || negb _); intros B10|]; exact B10.
  - destruct (rfina_blk R1 m1 M1 (set_insert X 0) HDI1 HRG1 Hstr Hbs Hsn) as (R4 & Hms4 & HRG4 & Z1 & Hargs & Hfr4).
    assert (HK4 : KEEP regs0 R4) by (keep_via HK1 Hfr4).
    unfold DeflRle6u_4.rfina_pc in Hms4.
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
  ZR6u m S p zp X /\ agree_out (ZRFo DRLE_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m /\ rod6u m /\ ROM m
  /\ (forall x, mem x <> None -> m x <> None)
  /\ lzk ds X.
Proof.
  intros m1 m X (HB & HR & HS3) Hag1.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  assert (HagO : agree_out (ZRFo DRLE_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m).
  { eapply agree_out_trans.
    - eapply agree_out_weaken; [exact Hag1|]. unfold ZRFo, DRLE_FRAME6u. cbn [in_franges]. intros x Hx. lia.
    - eapply agree_out_weaken; [exact HAG|]. unfold DeflKit6u.GDo, ZRFo, DRLE_FRAME6u, DRLE_FR6u, ds6_SIZE, zsl_SIZE. cbn [in_franges]. intros x Hx. lia. }
  split; [| split; [exact HagO | split; [exact HRC | split; [exact HRD | split; [exact HGR0|]]]]].
  - unfold ZR6u, ds6u_windowA, ds6u_prevA, ds6u_headA, ds6u_arrays. repeat (split; [assumption|]). exact Zo.
  - destruct HS3 as (E1 & E2 & E3). destruct HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
    pose proof HB as (_ & _ & _ & _ & Epbl & _). unfold lzk.
    repeat (split; [first [assumption | lia]|]). exact Hol.
Qed.

Lemma bvneq' : forall (r k : reg) (z : Z), (bv_unsigned r =? bv_unsigned k) = false -> bv_unsigned k = z -> bv_unsigned r <> z.
Proof. intros r k z H <-. apply Z.eqb_neq. exact H. Qed.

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
Proof.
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
  rle_safe6u FBSAFE ds flush ->
  getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_deflate_rle) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ ZR6u m' S p zp (fst (deflate_rle ds flush))
    /\ getr R 10 = zw (bs_code (snd (deflate_rle ds flush)))
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out (ZRFo DRLE_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_rle ds flush))))))) mem m'
    /\ rod6u m'
    /\ ROM m'
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ lzk ds (fst (deflate_rle ds flush)).
Proof.
  intros regs (HLO & HTL) P10 P11 P2 P1.
  rewrite deflate_rle_eq.
  revert HLO HTL. generalize (lz_fuel ds). intros n HLO HTL.
  destruct (rpro_blk regs P10 P11 P2 P1) as (R0 & M0 & Hms0 & HDI0 & HFRM & HL0 & HRG0 & Hfr0 & Hag0).
  assert (HK0 : KEEP regs R0).
  { unfold KEEP. rewrite (Hfr0 3%bv eq_refl), (Hfr0 4%bv eq_refl). split; reflexivity. }
  destruct (loop_run n regs R0 M0 M0 ds HDI0 HRG0 HK0 HL0 HLO) as (R3 & M3 & HDI3 & HK3 & HX3).
  unfold LEXIT in HX3.
  revert HTL HDI3 HX3. generalize (fst (deflate_rle_loop n ds flush)). intros XL HTL HDI3 HX3.
  assert (FIN : forall R M X (code : Z),
            DI M0 M X -> KEEP regs R -> getr R 10 = zw code -> getr R 2 = zw SP ->
            msteps s6u_segs (mkst regs ((waddr! AddrU.f_deflate_rle) : word) mem s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x5e8)) : word) M s6u_rom) ->
            exists R' m',
              msteps s6u_segs (mkst regs ((waddr! AddrU.f_deflate_rle) : word) mem s6u_rom) (mkst R' ra m' s6u_rom)
              /\ ZR6u m' S p zp X /\ getr R' 10 = zw code /\ getr R' 2 = zw sp
              /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R' r = getr regs r)
              /\ agree_out (ZRFo DRLE_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m' /\ rod6u m' /\ ROM m'
              /\ (forall x, mem x <> None -> m' x <> None)
              /\ lzk ds X).
  { intros R M X code HDI HK A10 A2 Hms.
    destruct (repi_blk R regs M0 M X HDI (FRM_keep M0 M X regs HDI HFRM) P1 A2)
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

Theorem deflate_rle_run6u_ok :
  forall (ROM : (word -> option byte) -> Prop) (FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop),
    memcpy_run6u -> memset_run6u -> adler32_run6u ROM -> tr_flush_bits_run6u -> tr_flush_block_run6u FBSAFE ->
    rom_local6u ROM ->
    deflate_rle_run6u ROM (fun ds flush => DWF ds /\ rle_safe6u FBSAFE ds flush).
Proof.
  intros ROM FBSAFE MEMCPY MEMSET ADLER TFBITS TFB HRL.
  unfold deflate_rle_run6u, lz_contract6u.
  intros mem S p zp ds flush ra sp regs HL Hret HZR HROM [HWF HSAFE] Hfl P10 P11 P2 P1.
  assert (HKK : 0 <= DRLE_FR6u <= DRLE_FRAME6u) by (unfold DRLE_FRAME6u, DRLE_FR6u; lia).
  destruct (deflate_rle_run ROM mem S p zp ds flush ra sp
              {| dsh_L := HL; dsh_ret := Hret; dsh_zr := HZR; dsh_flush := Hfl; dsh_wf := HWF; dsh_rom := HROM; dsh_roml := HRL;
                 dsh_K := HKK |}
              MEMCPY MEMSET ADLER TFBITS FBSAFE TFB
              regs HSAFE P10 P11 P2 P1)
    as (R & m' & Hms & HZ & A10 & A2 & Hfr & Hag & Hrc & Hrd & Hgr & Hk).
  exists R, m'. unfold A6U_DEFLATE_RLE. replace (zw AddrU.f_deflate_rle) with ((waddr! AddrU.f_deflate_rle) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZ|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr | exact Hk].
Qed.
End FXG.
