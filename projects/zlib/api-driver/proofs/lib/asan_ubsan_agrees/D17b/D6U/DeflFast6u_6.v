(*         (Part D, unit E, E3 route (iii),           ): deflate_fast on the dsl image (D6U), one loop iteration.
   The flush-block arms (the loop's FLUSH_BLOCK(s, 0) and the tail's FLUSH_BLOCK(s, 1) / (s, 0)), the bflush exit
   shared by the match and the literal, the match (tally, then the insert loop or no inserts), the dispatch,
   INSERT_STRING with longest_match, and [trip]: one iteration from the loop head against DeflFast6u_M.f_body under
   DeflFast6u_S.fstep_ok. Same structure as DeflSlow6u_9 / DeflHuff6u_3; callees through DeflCall6u / FlushPend6u. *)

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
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u FlushPend6u DeflCall6u
  DeflFast6u_M DeflFast6u_S DeflFast6u_1 DeflFast6u_2 DeflFast6u_2c DeflFast6u_3 DeflFast6u_4 DeflFast6u_5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require DeflSlow6_9p.   (* image-free wrap / pending facts of the flush steps, as D6U/DeflSlow6u_9 *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* deflate_fast's frame fits the shared call kit (DeflCall6u: FR + 336 <= K; FlushPend6u: FR + 48 <= K). *)
Lemma fast_kf : DFAST_FR6u + 336 <= DFAST_FRAME6u.
Proof. unfold DFAST_FR6u, DFAST_FRAME6u. lia. Qed.
Lemma fast_k48 : DFAST_FR6u + 48 <= DFAST_FRAME6u.
Proof. unfold DFAST_FR6u, DFAST_FRAME6u. lia. Qed.
Lemma fast_fr0 : 0 < DFAST_FR6u.
Proof. unfold DFAST_FR6u. lia. Qed.

(* the model facts the blocks read off the match states *)
Lemma fdist_st_keeps : forall X,
  ds_strstart (fdist_st X) = ds_strstart X /\ ds_match_length (fdist_st X) = ds_match_length X
  /\ ds_lookahead (fdist_st X) = ds_lookahead X - ds_match_length X
  /\ ds_sym_next (fdist_st X) = ds_sym_next X + 3 /\ ds_sym_end (fdist_st X) = ds_sym_end X
  /\ ds_window (fdist_st X) = ds_window X /\ ds_head (fdist_st X) = ds_head X /\ ds_ins_h (fdist_st X) = ds_ins_h X
  /\ ds_hash_mask (fdist_st X) = ds_hash_mask X /\ ds_w_mask (fdist_st X) = ds_w_mask X
  /\ ds_hash_shift (fdist_st X) = ds_hash_shift X /\ ds_max_lazy_match (fdist_st X) = ds_max_lazy_match X.
Proof. intros X. unfold fdist_st. cbv zeta. cbn [set_tree_fc tree_fc]. dsred. repeat split; reflexivity. Qed.

Lemma flit_st_str : forall X, ds_strstart (flit_st X) = ds_strstart X + 1.
Proof. intros X. unfold flit_st. cbv zeta. cbn [set_tree_fc tree_fc]. dsred. reflexivity. Qed.

Lemma fml0_st_str : forall T, ds_strstart (fml0_st T) = ds_strstart T + ds_match_length T.
Proof. intros T. unfold fml0_st. cbv zeta. dsred. reflexivity. Qed.

Lemma fins_st_str : forall T, ds_strstart (fins_st T)
  = ds_strstart (deflate_fast_insert (Z.to_nat (ds_match_length T - 1)) (set_match_length T (ds_match_length T - 1))) + 1.
Proof. intros T. unfold fins_st. cbv zeta. dsred. reflexivity. Qed.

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
Local Abbreviation SP := (sp - 112).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DFAST_FRAME6u DFAST_FR6u.
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis MEMSET : memset_run6u.
Hypothesis ADLER : adler32_run6u ROM.
Hypothesis TFBITS : tr_flush_bits_run6u.
Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
Hypothesis TFB : tr_flush_block_run6u FBSAFE.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DFAST_FRAME6u DFAST_FR6u).

Let HL : ZRH6u DFAST_FRAME6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation HREGS := (DeflFast6u_1.HREGS S flush sp).
Local Abbreviation HREGS_via3 := (DeflFast6u_1.HREGS_via S flush sp).
Local Abbreviation head_blk := (DeflFast6u_1.head_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fillr_blk := (DeflFast6u_1.fillr_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation ret0_blk := (DeflFast6u_1.ret0_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation ins_blk := (DeflFast6u_1.ins_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation hck_blk := (DeflFast6u_1.hck_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation mlk_blk := (DeflFast6u_1.mlk_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation lmret_blk := (DeflFast6u_1.lmret_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation dist_blk := (DeflFast6u_2c.dist_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation insa_blk := (DeflFast6u_3.insa_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation ins_loop := (DeflFast6u_3.ins_loop ROM mem S p zp ds flush ra sp HH).
Local Abbreviation insx_blk := (DeflFast6u_3.insx_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation ml0_blk := (DeflFast6u_3.ml0_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation FLS := (DeflFast6u_3.FLS p).
Local Abbreviation FILIS := (DeflFast6u_3.FILIS ds).
Local Abbreviation lit_blk := (DeflFast6u_4.lit_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fba_blk := (DeflFast6u_4.fba_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fbb_blk := (DeflFast6u_4.fbb_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fbe_blk := (DeflFast6u_4.fbe_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation ret1_blk := (DeflFast6u_4.ret1_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fin4e_blk := (DeflFast6u_5.fin4e_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fin0e_blk := (DeflFast6u_5.fin0e_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation call_fb := (DeflCall6u.call_fb ROM mem S p zp ds flush ra sp DFAST_FRAME6u DFAST_FR6u HH fast_kf fast_fr0 MEMCPY MEMSET FBSAFE TFB).
Local Abbreviation call_fw := (DeflCall6u.call_fw ROM mem S p zp ds flush ra sp DFAST_FRAME6u DFAST_FR6u HH fast_kf fast_fr0 MEMCPY MEMSET ADLER).
Local Abbreviation call_lm := (DeflCall6u.call_lm ROM mem S p zp ds flush ra sp DFAST_FRAME6u DFAST_FR6u HH fast_kf fast_fr0).
Local Abbreviation call_fp := (FlushPend6u.call_fp ROM mem S p zp ds flush ra sp DFAST_FRAME6u DFAST_FR6u HH fast_k48 fast_fr0 MEMCPY TFBITS).
Local Abbreviation flush_ok := (flush_ok6 FBSAFE).
Local Abbreviation fb_bufp := (DeflSlow6_6_free.fb_bufp p).
Local Abbreviation fb_len := DeflSlow6_6_free.fb_len.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac hregs_via HRG Hfr := apply (HREGS_via3 _ _ _ HRG Hfr); reflexivity.

(* ------------------------------------------------------------------ *)
(* The caller's registers deflate_fast never touches: gp, tp (it saves s0 .. s11) *)
(* ------------------------------------------------------------------ *)

Definition KEEP (regs0 R : bvmap 5 word) : Prop := getr R 3 = getr regs0 3 /\ getr R 4 = getr regs0 4.

Lemma KEEP_via : forall regs0 R R' L,
  KEEP regs0 R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  reg_in 3%bv L = false -> reg_in 4%bv L = false -> KEEP regs0 R'.
Proof.
  intros regs0 R R' L (A3 & A4) Hfr E3 E4. unfold KEEP. rewrite (Hfr _ E3), (Hfr _ E4). split; assumption.
Qed.

Lemma KEEP_refl : forall regs, KEEP regs regs.
Proof. intros regs. split; reflexivity. Qed.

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

(* longest_match keeps s0 .. s11 and sp outright *)
Lemma HREGS_lm : forall R R',
  HREGS R -> getr R' 2 = getr R 2 -> getr R' 8 = getr R 8 -> getr R' 9 = getr R 9 -> getr R' 18 = getr R 18
  -> getr R' 19 = getr R 19 -> getr R' 20 = getr R 20 -> getr R' 21 = getr R 21 -> getr R' 22 = getr R 22
  -> getr R' 23 = getr R 23 -> getr R' 24 = getr R 24 -> getr R' 25 = getr R 25 -> getr R' 26 = getr R 26
  -> getr R' 27 = getr R 27 -> HREGS R'.
Proof.
  intros R R' (A8 & A2 & A9 & A18 & A19 & A20 & A21 & A22 & A23 & A24 & A25 & A26 & A27)
         E2 E8 E9 E18 E19 E20 E21 E22 E23 E24 E25 E26 E27.
  unfold DeflFast6u_1.HREGS. rewrite E2, E8, E9, E18, E19, E20, E21, E22, E23, E24, E25, E26, E27.
  repeat split; assumption.
Qed.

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

(* ------------------------------------------------------------------ *)
(* block_start := strstart, then flush_pending, at the three return sites *)
(* ------------------------------------------------------------------ *)

Lemma fp_sequ : forall (PC RA : word),
  (PC = ((waddr! (AddrU.f_deflate_fast + 0x5c4)) : word) /\ RA = ((waddr! (AddrU.f_deflate_fast + 0x5d4)) : word))
  \/ (PC = ((waddr! (AddrU.f_deflate_fast + 0x6b8)) : word) /\ RA = ((waddr! (AddrU.f_deflate_fast + 0x6c8)) : word))
  \/ (PC = ((waddr! (AddrU.f_deflate_fast + 0x720)) : word) /\ RA = ((waddr! (AddrU.f_deflate_fast + 0x730)) : word)) ->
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
  destruct (fbb_blk PC RA regs m1 m X8 HPC HDI HRG Hstr) as (R1 & M1 & Hms1 & HDI1 & HRG1 & A10 & A1 & A2 & Hfr1).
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

(* ------------------------------------------------------------------ *)
(* The loop's FLUSH_BLOCK(s, 0): +0x574 -> loop head, or return need_more *)
(* ------------------------------------------------------------------ *)

Lemma from_fb : forall regs0 regs m1 m X,
  DI m1 m X -> HREGS regs -> KEEP regs0 regs -> getr regs 12 = zw (ds_strstart X) ->
  flush_ok X 0 ->
  exists R M,
    DI m1 M (fst (flush_block X 0)) /\ KEEP regs0 R
    /\ match snd (flush_block X 0) with
       | Some bs => msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x558)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_fast + 0x74c)) : word) M s6u_rom)
                    /\ getr R 10 = zw (bs_code bs) /\ getr R 2 = zw SP
       | None => msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x558)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_fast + 0x80)) : word) M s6u_rom)
                 /\ HREGS R
       end.
Proof.
  intros regs0 regs m1 m X HDI HRG HK Q12 HFO.
  pose proof (di_sizes _ _ _ HDI) as (Ews & Ehs & Elbs). pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof HFO as HFO'. unfold flush_ok6 in HFO'. rewrite Elbs, Ews in HFO'.
  destruct HFO' as (_ & _ & Hsb & Hbs & Hstr & Hs31 & _ & Hstr8 & HREST).
  destruct (fba_blk regs m1 m X HDI HRG Q12 ltac:(lia) ltac:(lia)) as (R1 & Hms1 & HRG1 & A10 & A11 & A12 & A13 & A1 & A2 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  destruct (call_fb_at regs0 R1 m1 m X ((waddr! (AddrU.f_deflate_fast + 0x5c4)) : word) 0 HDI HK1 ltac:(retok) HFO ltac:(lia) A10 A11 A12 A13 A2 A1)
    as (R2 & m2 & Hms2 & HDI2 & HK2 & Hfr2).
  assert (HRG2 : HREGS R2) by exact (HREGS_fbc _ _ HRG1 Hfr2).
  rewrite flush_block_fst, flush_block_snd, flush_block_fst, flush_block_only_eq. cbv zeta.
  replace (negb (0 =? 0)) with false by reflexivity.
  revert Hstr8 HREST HDI2.
  generalize (tr_flush_block X (if 0 <=? ds_block_start X then Some (wrap32 (ds_block_start X)) else None) (wrap64 (ds_strstart X - ds_block_start X)) 0).
  intros X8 Hstr8 HREST HDI2.
  destruct (fp_sequ ((waddr! (AddrU.f_deflate_fast + 0x5c4)) : word) ((waddr! (AddrU.f_deflate_fast + 0x5d4)) : word) ltac:(left; split; reflexivity) regs0 R2 m1 m2 X8 HDI2 HRG2 HK2 Hstr8 HREST)
    as (R6 & m6 & Hms6 & HDI6 & HRG6 & HK6).
  cbv zeta in HDI6. revert HDI6. generalize (tr_flush_bits (set_block_start X8 (ds_strstart X8))); intros X10.
  generalize (if fp_len X10 =? 0 then X10 else fp_tail X10 (fp_len X10)); intros X11 HDI6.
  pose proof (avail_bound _ _ _ HDI6) as Hav11.
  destruct (fbe_blk R6 m1 m6 X11 HDI6 HRG6 Hav11) as (R8 & Hms8 & HRG8 & Z10 & Hfr8).
  assert (HK8 : KEEP regs0 R8) by (keep_via HK6 Hfr8).
  exists R8, m6. split; [exact HDI6|]. split; [exact HK8|].
  unfold DeflSlow6_6_free.avail_pc in Hms8.
  revert Hms8. destruct (Z.eqb_spec (cs_avail_out (ds_strm X11)) 0) as [Hz|Hnz]; intros Hms8.
  - cbn [bs_code]. split; [| split; [exact (Z10 Hz) | destruct HRG8 as (_ & W2 & _); exact W2]].
    eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms6 | exact Hms8].
  - split; [| exact HRG8].
    eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms6 | exact Hms8].
Qed.

(* ------------------------------------------------------------------ *)
(* The tail's FLUSH_BLOCK(s, 1) (Z_FINISH) and FLUSH_BLOCK(s, 0), from the _tr_flush_block call to +0x750 *)
(* ------------------------------------------------------------------ *)

Lemma from_fbt : forall regs0 regs m1 m X,
  DI m1 m X -> HREGS regs -> KEEP regs0 regs ->
  getr regs 10 = zw S -> getr regs 11 = zw (fb_bufp X) -> getr regs 12 = zw (fb_len X) ->
  getr regs 13 = zw 1 -> getr regs 1 = ((waddr! (AddrU.f_deflate_fast + 0x6b8)) : word) ->
  0 <= ds_wrap X < 2 ^ 31 ->
  flush_ok X 1 ->
  exists R M,
    DI m1 M (fst (flush_block X 1)) /\ KEEP regs0 R
    /\ msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_flush_block) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_fast + 0x74c)) : word) M s6u_rom)
    /\ getr R 10 = zw (match snd (flush_block X 1) with
                       | Some bs => if negb (ds_pending (fst (flush_block X 1)) =? 0) || negb (ds_wrap (fst (flush_block X 1)) =? 0) then bs_code bs else 3
                       | None => 3 end)
    /\ getr R 2 = zw SP.
(* zlib 1.4 (                 ; STATEMENT CHANGE, the register-level fact of DeflFast6u_5.fin4e_blk): after the
   last block, a full output buffer gives finish_started only when the flushed state still has pending output or
   the stream has a wrapper; else finish_done. The new premise is the wrap range fin4e_blk reads. The proof is
   flush's 1.4 D6U/DeflSlow6u_9.from_fbt with the general tail block (wrap and the pending bound carried to it). *)
Proof.
  intros regs0 regs m1 m X HDI HRG HK A10 A11 A12 A13 A1 Hwr HFO.
  pose proof (di_sizes _ _ _ HDI) as (Ews & Ehs & Elbs). pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof HFO as HFO'. unfold flush_ok6 in HFO'. rewrite Elbs, Ews in HFO'.
  destruct HFO' as (_ & _ & Hsb & Hbs & Hstr & Hs31 & _ & Hstr8 & HREST).
  pose proof HRG as (P8 & P2 & _).
  destruct (call_fb_at regs0 regs m1 m X ((waddr! (AddrU.f_deflate_fast + 0x6b8)) : word) 1 HDI HK ltac:(retok) HFO ltac:(lia) A10 A11 A12 A13 P2 A1)
    as (R2 & m2 & Hms2 & HDI2 & HK2 & Hfr2).
  assert (HRG2 : HREGS R2) by exact (HREGS_fbc _ _ HRG Hfr2).
  rewrite flush_block_fst, flush_block_snd, flush_block_fst, flush_block_only_eq. cbv zeta.
  replace (negb (1 =? 0)) with true by reflexivity.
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
  destruct (fp_sequ ((waddr! (AddrU.f_deflate_fast + 0x6b8)) : word) ((waddr! (AddrU.f_deflate_fast + 0x6c8)) : word) ltac:(right; left; split; reflexivity) regs0 R2 m1 m2 X8 HDI2 HRG2 HK2 Hstr8 HREST)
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
  destruct (fin4e_blk R6 m1 m6 X11 HDI6 HRG6 Hav11 P11 ltac:(rewrite W11; exact Hwr)) as (R8 & Hms8 & HRG8 & Z10 & Hfr8).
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
  getr regs 13 = zw 0 -> getr regs 1 = ((waddr! (AddrU.f_deflate_fast + 0x720)) : word) ->
  flush_ok X 0 ->
  exists R M,
    DI m1 M (fst (flush_block X 0)) /\ KEEP regs0 R
    /\ msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_flush_block) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_fast + 0x74c)) : word) M s6u_rom)
    /\ getr R 10 = zw (match snd (flush_block X 0) with Some bs => bs_code bs | None => 1 end)
    /\ getr R 2 = zw SP.
Proof.
  intros regs0 regs m1 m X HDI HRG HK A10 A11 A12 A13 A1 HFO.
  pose proof (di_sizes _ _ _ HDI) as (Ews & Ehs & Elbs). pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof HFO as HFO'. unfold flush_ok6 in HFO'. rewrite Elbs, Ews in HFO'.
  destruct HFO' as (_ & _ & Hsb & Hbs & Hstr & Hs31 & _ & Hstr8 & HREST).
  pose proof HRG as (P8 & P2 & _).
  destruct (call_fb_at regs0 regs m1 m X ((waddr! (AddrU.f_deflate_fast + 0x720)) : word) 0 HDI HK ltac:(retok) HFO ltac:(lia) A10 A11 A12 A13 P2 A1)
    as (R2 & m2 & Hms2 & HDI2 & HK2 & Hfr2).
  assert (HRG2 : HREGS R2) by exact (HREGS_fbc _ _ HRG Hfr2).
  rewrite flush_block_fst, flush_block_snd, flush_block_fst, flush_block_only_eq. cbv zeta.
  replace (negb (0 =? 0)) with false by reflexivity.
  revert Hstr8 HREST HDI2.
  generalize (tr_flush_block X (if 0 <=? ds_block_start X then Some (wrap32 (ds_block_start X)) else None) (wrap64 (ds_strstart X - ds_block_start X)) 0).
  intros X8 Hstr8 HREST HDI2.
  destruct (fp_sequ ((waddr! (AddrU.f_deflate_fast + 0x720)) : word) ((waddr! (AddrU.f_deflate_fast + 0x730)) : word) ltac:(right; right; split; reflexivity) regs0 R2 m1 m2 X8 HDI2 HRG2 HK2 Hstr8 HREST)
    as (R6 & m6 & Hms6 & HDI6 & HRG6 & HK6).
  cbv zeta in HDI6. revert HDI6. generalize (tr_flush_bits (set_block_start X8 (ds_strstart X8))); intros X10.
  generalize (if fp_len X10 =? 0 then X10 else fp_tail X10 (fp_len X10)); intros X11 HDI6.
  pose proof (avail_bound _ _ _ HDI6) as Hav11.
  destruct (fin0e_blk R6 m1 m6 X11 HDI6 HRG6 Hav11) as (R8 & Hms8 & HRG8 & Z10 & Hfr8).
  assert (HK8 : KEEP regs0 R8) by (keep_via HK6 Hfr8).
  unfold DeflSlow6_6_free.avail_pc in Hms8.
  revert Hms8. destruct (Z.eqb_spec (cs_avail_out (ds_strm X11)) 0) as [Hz|Hnz]; intros Hms8.
  - exists R8, m6. split; [exact HDI6|]. split; [exact HK8|].
    split; [eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms6 | exact Hms8]|].
    split; [cbn [bs_code]; exact (Z10 Hz) | destruct HRG8 as (_ & W2 & _); exact W2].
  - destruct (ret1_blk R8 m6 HRG8) as (R9 & Hms9 & HRG9 & Z1 & Hfr9).
    exists R9, m6. split; [exact HDI6|]. split; [keep_via HK8 Hfr9|].
    split; [eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms6|]; eapply msteps_trans; [exact Hms8 | exact Hms9]|].
    split; [exact Z1 | destruct HRG9 as (_ & W2 & _); exact W2].
Qed.

(* ------------------------------------------------------------------ *)
(* The exits of one iteration                                          *)
(* ------------------------------------------------------------------ *)

Definition EXITS (regs : bvmap 5 word) (pc : word) (m : word -> option byte)
           (R : bvmap 5 word) (M : word -> option byte) (r : deflate_state * loop_out) : Prop :=
  match snd r with
  | LCont => HREGS R /\ msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_fast + 0x80)) : word) M s6u_rom)
  | LBreak => HREGS R /\ msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_fast + 0x5f8)) : word) M s6u_rom)
  | LRet bs => getr R 10 = zw (bs_code bs) /\ getr R 2 = zw SP
               /\ msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_fast + 0x74c)) : word) M s6u_rom)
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

(* the bflush test after a tally (both end at sym_pc): flush when sym_buf is full, else back to the loop head *)
Lemma bf_exit : forall regs0 regs R1 m1 m M1 X' (pc0 : word) sn se,
  msteps s6u_segs (mkst regs pc0 m s6u_rom) (mkst R1 (DeflFast6u_3.sym_pc sn se) M1 s6u_rom) ->
  DI m1 M1 X' -> HREGS R1 -> KEEP regs0 R1 -> getr R1 12 = zw (ds_strstart X') ->
  (sn = se -> flush_ok X' 0) ->
  exists R M, DI m1 M (fst (st_bflush X' (sn =? se))) /\ KEEP regs0 R /\ EXITS regs pc0 m R M (st_bflush X' (sn =? se)).
Proof.
  intros regs0 regs R1 m1 m M1 X' pc0 sn se Hms1 HDI1 HRG1 HK1 Q12 HFO.
  unfold DeflFast6u_3.sym_pc in Hms1. unfold st_bflush.
  revert Hms1. destruct (Z.eqb_spec sn se) as [Hb|Hb]; intros Hms1.
  - destruct (from_fb regs0 R1 m1 M1 X' HDI1 HRG1 HK1 Q12 (HFO Hb)) as (R & M & HDI' & HK' & HX).
    revert HDI' HX. destruct (flush_block X' 0) as [X2 o]. intros HDI' HX. cbn [fst snd] in HDI', HX |- *.
    exists R, M. destruct o as [bs|]; cbn [fst snd].
    + split; [exact HDI'|]. split; [exact HK'|]. unfold EXITS. cbn [snd].
      destruct HX as (Hms & B10 & B2). split; [exact B10|]. split; [exact B2|]. eapply msteps_trans; [exact Hms1 | exact Hms].
    + split; [exact HDI'|]. split; [exact HK'|]. unfold EXITS. cbn [snd].
      destruct HX as (Hms & HRG'). split; [exact HRG'|]. eapply msteps_trans; [exact Hms1 | exact Hms].
  - exists R1, M1. cbn [fst snd]. split; [exact HDI1|]. split; [exact HK1|].
    unfold EXITS. cbn [snd]. split; [exact HRG1 | exact Hms1].
Qed.

(* ------------------------------------------------------------------ *)
(* The literal (+0x480) and the match (+0x18c)                         *)
(* ------------------------------------------------------------------ *)

Local Abbreviation fdisp_ok := (fdisp_ok FBSAFE ws).

Lemma from_lit : forall regs0 regs m1 m X,
  DI m1 m X -> HREGS regs -> KEEP regs0 regs -> fdisp_ok X -> ds_match_length X < 3 ->
  exists R M, DI m1 M (fst (st_bflush (fst (fdisp X)) (snd (fdisp X)))) /\ KEEP regs0 R
    /\ EXITS regs ((waddr! (AddrU.f_deflate_fast + 0x464)) : word) m R M (st_bflush (fst (fdisp X)) (snd (fdisp X))).
Proof.
  intros regs0 regs m1 m X HDI HRG HK (SI & Hl1 & H262 & _ & HFB) Hml.
  pose proof (di_sizes _ _ _ HDI) as (Ews & Ehs & Elbs).
  destruct SI as [Sstr Ssl Slook Sih Shm Swm Shs Sml Sms Spl Spm Sma Sstrat Slazy Ssn Sse Swb Shb Spb Slh Slfc Sdfc].
  rewrite Ews in Ssl, Swb. rewrite Elbs in Ssn.
  destruct (lit_blk regs m1 m X HDI HRG Sstr ltac:(lia) Ssl ltac:(lia) ltac:(lia) Sse Swb Slfc)
    as (R1 & M1 & Hms1 & HDI1 & HRG1 & A12 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  unfold fdisp. replace (3 <=? ds_match_length X) with false by (symmetry; apply Z.leb_gt; lia). cbn [fst snd].
  unfold fdisp in HFB. replace (3 <=? ds_match_length X) with false in HFB by (symmetry; apply Z.leb_gt; lia). cbn [fst] in HFB.
  unfold DeflFast6u_4.lit_pc in Hms1.
  apply (bf_exit regs0 regs R1 m1 m M1 (flit_st X) _ (ds_sym_next X + 3) (ds_sym_end X) Hms1 HDI1 HRG1 HK1
           ltac:(rewrite flit_st_str; exact A12) HFB).
Qed.

(* the match with no inserts, from +0x3ec to the bflush exit *)
Lemma from_ml0 : forall regs0 regs R1 m1 m M1 T (pc0 : word) sn se,
  msteps s6u_segs (mkst regs pc0 m s6u_rom) (mkst R1 ((waddr! (AddrU.f_deflate_fast + 0x3d0)) : word) M1 s6u_rom) ->
  DI m1 M1 T -> HREGS R1 -> KEEP regs0 R1 ->
  getr R1 12 = zw (ds_match_length T) -> getr R1 10 = zw sn -> getr R1 11 = zw se ->
  0 <= ds_match_length T <= 258 -> 0 <= ds_strstart T -> ds_strstart T + ds_match_length T + 2 <= 2 * ws ->
  ds_hash_mask T = hs - 1 -> 0 <= ds_hash_shift T < 32 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window T) j < 256) ->
  0 <= sn < 2 ^ 32 -> 0 <= se < 2 ^ 32 ->
  (sn = se -> flush_ok (fml0_st T) 0) ->
  exists R M, DI m1 M (fst (st_bflush (fml0_st T) (sn =? se))) /\ KEEP regs0 R
    /\ EXITS regs pc0 m R M (st_bflush (fml0_st T) (sn =? se)).
Proof.
  intros regs0 regs R1 m1 m M1 T pc0 sn se Hms1 HDI1 HRG1 HK1 A12 A10 A11 Hml Hs0 Hroom Hhm Hsh Hwb Hsn Hse HFB.
  destruct (ml0_blk R1 m1 M1 T sn se HDI1 HRG1 A12 A10 A11 Hml Hs0 Hroom Hhm Hsh Hwb Hsn Hse)
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & A12' & Hfr2).
  assert (HK2 : KEEP regs0 R2) by (keep_via HK1 Hfr2).
  assert (Hms12 : msteps s6u_segs (mkst regs pc0 m s6u_rom) (mkst R2 (DeflFast6u_3.sym_pc sn se) M2 s6u_rom))
    by (eapply msteps_trans; [exact Hms1 | exact Hms2]).
  assert (Q12 : getr R2 12 = zw (ds_strstart (fml0_st T))) by (rewrite fml0_st_str; exact A12').
  exact (bf_exit regs0 regs R2 m1 m M2 (fml0_st T) pc0 sn se Hms12 HDI2 HRG2 HK2 Q12 HFB).
Qed.

(* the match with inserts, from +0x2fc through the loop and +0x3e0 to the bflush exit *)
Lemma from_insp : forall regs0 regs R1 m1 m M1 T (pc0 : word) sn se,
  msteps s6u_segs (mkst regs pc0 m s6u_rom) (mkst R1 ((waddr! (AddrU.f_deflate_fast + 0x2e0)) : word) M1 s6u_rom) ->
  DI m1 M1 T -> HREGS R1 -> KEEP regs0 R1 ->
  getr R1 12 = zw (ds_match_length T) -> getr R1 10 = zw sn -> getr R1 11 = zw se ->
  3 <= ds_match_length T <= 258 -> 0 <= ds_strstart T -> ds_strstart T + ds_match_length T + 2 <= 2 * ws ->
  0 <= ds_ins_h T < 2 ^ 31 -> ds_hash_mask T = hs - 1 -> ds_w_mask T = ws - 1 -> 0 <= ds_hash_shift T < 32 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window T) j < 256) ->
  (forall j, 0 <= j < hs -> 0 <= arr_get (ds_head T) j < 65536) -> arr_len (ds_head T) = hs ->
  0 <= sn < 2 ^ 32 -> 0 <= se < 2 ^ 32 ->
  (sn = se -> flush_ok (fins_st T) 0) ->
  exists R M, DI m1 M (fst (st_bflush (fins_st T) (sn =? se))) /\ KEEP regs0 R
    /\ EXITS regs pc0 m R M (st_bflush (fins_st T) (sn =? se)).
Proof.
  intros regs0 regs R1 m1 m M1 T pc0 sn se Hms1 HDI1 HRG1 HK1 A12 A10 A11 Hml Hs0 Hroom Hih Hhm Hwm Hsh Hwb Hhb Lh Hsn Hse HFB.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  destruct (insa_blk R1 m1 M1 T sn se HDI1 HRG1 A12 A10 A11 ltac:(lia) Hs0 ltac:(lia) Hsh Hih Hsn Hse)
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & HFL2 & Hfr2).
  assert (HK2 : KEEP regs0 R2) by (keep_via HK1 Hfr2).
  assert (HFI0 : FILIS (set_match_length T (ds_match_length T - 1))).
  { unfold DeflFast6u_3.FILIS. dsred. repeat match goal with |- _ /\ _ => split end; try assumption; try lia. }
  assert (En : Z.of_nat (Z.to_nat (ds_match_length T - 1)) = ds_match_length T - 1) by (rewrite Z2Nat.id; lia).
  destruct (ins_loop (Z.to_nat (ds_match_length T - 1)) R2 m1 M2 (set_match_length T (ds_match_length T - 1)) sn se
              HDI2 HRG2 HFL2 HFI0 ltac:(dsred; rewrite En; reflexivity) ltac:(lia) ltac:(lia)
              ltac:(dsred; rewrite En; lia) ltac:(dsred; rewrite En; lia) Hsn Hse)
    as (R3 & M3 & Hms3 & HDI3 & HRG3 & HFL3 & HFI3 & G3 & G4 & E3m & E3s & E3n & E3e & E3l).
  assert (HK3 : KEEP regs0 R3) by (destruct HK2 as [K3 K4]; split; [rewrite G3; exact K3 | rewrite G4; exact K4]).
  unfold fins_st in HFB |- *. cbv zeta in HFB |- *.
  revert HDI3 HRG3 HFL3 HFI3 E3m E3s E3n E3e E3l HFB.
  generalize (deflate_fast_insert (Z.to_nat (ds_match_length T - 1)) (set_match_length T (ds_match_length T - 1))) as U.
  intros U HDI3 HRG3 HFL3 HFI3 E3m E3s E3n E3e E3l HFB.
  dsred in E3s. rewrite En in E3s.
  destruct (insx_blk R3 m1 M3 U sn se HDI3 HRG3 HFL3 ltac:(lia) ltac:(lia) Hsn Hse)
    as (R4 & M4 & Hms4 & HDI4 & HRG4 & A12' & Hfr4).
  assert (HK4 : KEEP regs0 R4) by (keep_via HK3 Hfr4).
  assert (Hms14 : msteps s6u_segs (mkst regs pc0 m s6u_rom) (mkst R4 (DeflFast6u_3.sym_pc sn se) M4 s6u_rom))
    by (eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3 | exact Hms4]).
  assert (Q12 : getr R4 12 = zw (ds_strstart (set_strstart U (ds_strstart U + 1)))) by (dsred; exact A12').
  exact (bf_exit regs0 regs R4 m1 m M4 (set_strstart U (ds_strstart U + 1)) pc0 sn se Hms14 HDI4 HRG4 HK4 Q12 HFB).
Qed.

Lemma from_postdist : forall regs0 regs R1 m1 m M1 T sn se,
  msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x18c)) : word) m s6u_rom)
         (mkst R1 (if ins_cond T then ((waddr! (AddrU.f_deflate_fast + 0x2e0)) : word) else ((waddr! (AddrU.f_deflate_fast + 0x3d0)) : word)) M1 s6u_rom) ->
  DI m1 M1 T -> HREGS R1 -> KEEP regs0 R1 ->
  getr R1 12 = zw (ds_match_length T) -> getr R1 10 = zw sn -> getr R1 11 = zw se ->
  3 <= ds_match_length T <= 258 -> 0 <= ds_strstart T -> ds_strstart T + ds_match_length T + 2 <= 2 * ws ->
  0 <= ds_ins_h T < 2 ^ 31 -> ds_hash_mask T = hs - 1 -> ds_w_mask T = ws - 1 -> 0 <= ds_hash_shift T < 32 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window T) j < 256) ->
  (forall j, 0 <= j < hs -> 0 <= arr_get (ds_head T) j < 65536) -> arr_len (ds_head T) = hs ->
  0 <= sn < 2 ^ 32 -> 0 <= se < 2 ^ 32 ->
  (sn = se -> flush_ok (if ins_cond T then fins_st T else fml0_st T) 0) ->
  exists R M, DI m1 M (fst (st_bflush (if ins_cond T then fins_st T else fml0_st T) (sn =? se))) /\ KEEP regs0 R
    /\ EXITS regs ((waddr! (AddrU.f_deflate_fast + 0x18c)) : word) m R M (st_bflush (if ins_cond T then fins_st T else fml0_st T) (sn =? se)).
Proof.
  intros regs0 regs R1 m1 m M1 T sn se Hms1 HDI1 HRG1 HK1 A12 A10 A11 Hml Hs0 Hroom Hih Hhm Hwm Hsh Hwb Hhb Lh Hsn Hse HFB.
  destruct (ins_cond T).
  - exact (from_insp regs0 regs R1 m1 m M1 T _ sn se Hms1 HDI1 HRG1 HK1 A12 A10 A11 Hml Hs0 Hroom Hih Hhm Hwm Hsh Hwb Hhb Lh Hsn Hse HFB).
  - exact (from_ml0 regs0 regs R1 m1 m M1 T _ sn se Hms1 HDI1 HRG1 HK1 A12 A10 A11 ltac:(lia) Hs0 Hroom Hhm Hsh Hwb Hsn Hse HFB).
Qed.

(** The kernel and [fst (a, b)]: a [cbn [fst snd]] (a conversion, checked by the kernel at Qed) of [fst (fmatch_st X, b)]
    made the kernel unfold fmatch_st / fdist_st first and not return in 300 s (       's               ,           ). These
    equations are real proof terms, so a rewrite with them leaves the kernel nothing to convert. *)
Lemma fst_pair6 : forall (A B : Type) (a : A) (b : B), fst (a, b) = a.
Proof. reflexivity. Qed.
Lemma snd_pair6 : forall (A B : Type) (a : A) (b : B), snd (a, b) = b.
Proof. reflexivity. Qed.
Lemma fmatch_st_eq : forall X, fmatch_st X = if ins_cond (fdist_st X) then fins_st (fdist_st X) else fml0_st (fdist_st X).
Proof. intros X. reflexivity. Qed.
Lemma dist_pc_eq : forall X, DeflFast6u_2.dist_pc X =
  if ins_cond (fdist_st X) then ((waddr! (AddrU.f_deflate_fast + 0x2e0)) : word) else ((waddr! (AddrU.f_deflate_fast + 0x3d0)) : word).
Proof. intros X. reflexivity. Qed.

Lemma from_match : forall regs0 regs m1 m X,
  DI m1 m X -> HREGS regs -> KEEP regs0 regs -> getr regs 10 = zw (ds_match_length X) ->
  fdisp_ok X -> 3 <= ds_match_length X ->
  exists R M, DI m1 M (fst (st_bflush (fst (fdisp X)) (snd (fdisp X)))) /\ KEEP regs0 R
    /\ EXITS regs ((waddr! (AddrU.f_deflate_fast + 0x18c)) : word) m R M (st_bflush (fst (fdisp X)) (snd (fdisp X))).
Proof.
  intros regs0 regs m1 m X HDI HRG HK Q10 (SI & Hl1 & H262 & HMT & HFB) Hml3.
  destruct (HMT Hml3) as (Hmlla & HD).
  pose proof (di_sizes _ _ _ HDI) as (Ews & Ehs & Elbs). pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (wf_lbs _ HWF) as Wlbs.
  destruct SI as [Sstr Ssl Slook Sih Shm Swm Shs Sml Sms Spl Spm Sma Sstrat Slazy Ssn Sse Swb Shb Spb Slh Slfc Sdfc].
  rewrite Ews in Ssl, Swb, Swm. rewrite Elbs in Ssn. rewrite Ehs in Shm, Shb, Slh.
  destruct (dist_blk regs m1 m X HDI HRG Q10 ltac:(lia) ltac:(lia) Sms ltac:(lia) ltac:(lia) ltac:(lia) Sse Slazy Slfc Sdfc HD)
    as (R1 & M1 & Hms1 & HDI1 & HRG1 & A10 & A11 & A12 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  pose proof (fdist_st_keeps X) as (Ts & Tml & Tla & Tsn & Tse & Tw & Th & Tih & Thm & Twm & Ths & Tlz).
  assert (Hsn32 : 0 <= ds_sym_next X + 3 < 2 ^ 32) by lia. assert (Hse32 : 0 <= ds_sym_end X < 2 ^ 32) by lia.
  assert (EB : fdisp X = (fmatch_st X, ds_sym_next X + 3 =? ds_sym_end X)).
  { unfold fdisp. replace (3 <=? ds_match_length X) with true by (symmetry; apply Z.leb_le; lia). reflexivity. }
  rewrite EB, fst_pair6, fmatch_st_eq in HFB.
  rewrite EB, fst_pair6, snd_pair6, fmatch_st_eq.
  rewrite dist_pc_eq in Hms1.
  rewrite <- Tml in A12.
  exact (from_postdist regs0 regs R1 m1 m M1 (fdist_st X) (ds_sym_next X + 3) (ds_sym_end X) Hms1 HDI1 HRG1 HK1 A12 A10 A11
           ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Tih; lia) ltac:(rewrite Thm; exact Shm) ltac:(rewrite Twm; exact Swm)
           ltac:(rewrite Ths; exact Shs) ltac:(rewrite Tw; exact Swb) ltac:(rewrite Th; exact Shb) ltac:(rewrite Th; exact Slh)
           Hsn32 Hse32 HFB).
Qed.

Lemma from_disp : forall regs0 regs m1 m X,
  DI m1 m X -> HREGS regs -> KEEP regs0 regs -> getr regs 10 = zw (ds_match_length X) -> fdisp_ok X ->
  exists R M, DI m1 M (fst (st_bflush (fst (fdisp X)) (snd (fdisp X)))) /\ KEEP regs0 R
    /\ EXITS regs (DeflFast6u_1.mlk_pc X) m R M (st_bflush (fst (fdisp X)) (snd (fdisp X))).
Proof.
  intros regs0 regs m1 m X HDI HRG HK Q10 HDO. unfold DeflFast6u_1.mlk_pc.
  destruct (Z.leb_spec 3 (ds_match_length X)) as [M3|M3].
  - exact (from_match regs0 regs m1 m X HDI HRG HK Q10 HDO M3).
  - exact (from_lit regs0 regs m1 m X HDI HRG HK HDO M3).
Qed.

(* ------------------------------------------------------------------ *)
(* After the fill: INSERT_STRING (+0xa8) with longest_match, or straight to the match_length test (+0x184) *)
(* ------------------------------------------------------------------ *)

Local Abbreviation fhash_ok := (fhash_ok FBSAFE ws).

Lemma from_ins : forall regs0 regs m1 m s1,
  DI m1 m s1 -> HREGS regs -> KEEP regs0 regs -> fhash_ok s1 -> 3 <= ds_lookahead s1 ->
  exists R M, DI m1 M (fst (f_rest s1)) /\ KEEP regs0 R
    /\ EXITS regs ((waddr! (AddrU.f_deflate_fast + 0xa8)) : word) m R M (f_rest s1).
Proof.
  intros regs0 regs m1 m s1 HDI HRG HK (SI & Hl1 & H262 & HLM & HDO) Hl3.
  pose proof (di_sizes _ _ _ HDI) as (Ews & Ehs & Elbs). pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  pose proof SI as [Sstr Ssl Slook Sih Shm Swm Shs Sml Sms Spl Spm Sma Sstrat Slazy Ssn Sse Swb Shb Spb Slh Slfc Sdfc].
  rewrite Ews in Ssl, Swb, Swm. rewrite Ehs in Shm, Shb, Slh.
  destruct (ins_blk regs m1 m s1 HDI HRG Sstr ltac:(lia) Sih Shm Swm Shs Swb Shb) as (R1 & M1 & Hms1 & HDI1 & HRG1 & A11 & A10 & Hfr1).
  cbv zeta in Hms1, HDI1, A11, A10.
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  fold (hash_hh s1) in A11.
  unfold f_rest. rewrite (st_hash_hi s1 Hl3) in HLM, HDO |- *. cbn [fst snd] in HLM, HDO |- *.
  assert (Hhh : 0 <= hash_hh s1 < 65536).
  { unfold hash_hh. apply Shb.
    pose proof (update_hash_range s1 (ds_ins_h s1) (arr_get (ds_window s1) (ds_strstart s1 + 2)) ltac:(rewrite Shm; lia)) as Hu.
    rewrite Shm in Hu. lia. }
  destruct (hck_blk R1 m1 M1 (ins_str s1 (ds_strstart s1)) (hash_hh s1) HDI1 HRG1 A11
              ltac:(change (ds_strstart (ins_str s1 (ds_strstart s1))) with (ds_strstart s1); exact A10) Hhh
              ltac:(change (ds_strstart (ins_str s1 (ds_strstart s1))) with (ds_strstart s1); lia))
    as (R2 & Hms2 & HRG2 & HLMR & A2 & Hfr2).
  assert (HK2 : KEEP regs0 R2) by (keep_via HK1 Hfr2).
  unfold DeflFast6u_1.hck_pc in Hms2. unfold st_lmf in HDO |- *.
  set (s2 := ins_str s1 (ds_strstart s1)) in *.
  revert Hms2 HLMR HLM HDO. destruct (fl_cond s2 (hash_hh s1)) eqn:FC; intros Hms2 HLMR HLM HDO.
  - (* longest_match, ret +0x478 *)
    destruct (HLMR eq_refl) as (B10 & B11 & B1).
    destruct (HLM eq_refl) as (Lwb & Lpb & Ls0 & Ls258 & Lwm & Lpl & Lnice & Llook & Lgood & Lchain & Lch1 & Lcur & Lvis & Lml).
    pose proof (di_sizes _ _ _ HDI1) as (Ews2 & _ & _). rewrite Ews2 in Lwb, Lpb, Ls258, Lwm.
    destruct (call_lm R2 m1 M1 s2 (hash_hh s1) ((waddr! (AddrU.f_deflate_fast + 0x45c)) : word) HDI1 ltac:(retok)
                Lwb Lpb Ls0 Ls258 Lwm Lpl Lnice Llook Lgood Lchain Lch1 Lcur Lvis B1 A2 B10 B11)
      as (R3 & m3 & ms & Hms3 & Ems & HDI3 & R10 & R2' & R8 & R9 & R18 & R19 & R20 & R21 & R22 & R23 & R24 & R25 & R26 & R27 & Hfr3).
    assert (HRG3 : HREGS R3) by (apply (HREGS_lm R2 R3 HRG2); first [rewrite R2'; destruct HRG2 as (_ & W2 & _); exact (eq_sym W2) | assumption]).
    assert (HK3 : KEEP regs0 R3) by (keep_via HK2 Hfr3).
    destruct (lmret_blk R3 m1 m3 (set_match_start s2 ms) (snd (longest_match s2 (hash_hh s1))) HDI3 HRG3 R10 Lml)
      as (R4 & M4 & Hms4 & HDI4 & HRG4 & A10' & Hfr4).
    assert (HK4 : KEEP regs0 R4) by (keep_via HK3 Hfr4).
    rewrite Ems in HDO |- *.
    destruct (from_disp regs0 R4 m1 M4 (set_match_length (set_match_start s2 ms) (snd (longest_match s2 (hash_hh s1))))
                HDI4 HRG4 HK4 ltac:(dsred; exact A10') HDO) as (R & M & HDI' & HK' & HX).
    exists R, M. split; [exact HDI'|]. split; [exact HK'|].
    refine (EXITS_pre _ _ _ _ _ _ _ _ _ _ HX).
    eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3 | exact Hms4].
  - (* no longest_match: +0x184 *)
    pose proof HDO as ([_ _ _ _ _ _ _ Sml2 _ _ _ _ _ _ _ _ _ _ _ _ _ _] & _).
    destruct (mlk_blk R2 m1 M1 s2 HDI1 HRG2 Sml2) as (R3 & Hms3 & HRG3 & A10' & Hfr3).
    assert (HK3 : KEEP regs0 R3) by (keep_via HK2 Hfr3).
    destruct (from_disp regs0 R3 m1 M1 s2 HDI1 HRG3 HK3 A10' HDO) as (R & M & HDI' & HK' & HX).
    exists R, M. split; [exact HDI'|]. split; [exact HK'|].
    refine (EXITS_pre _ _ _ _ _ _ _ _ _ _ HX).
    eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms3].
Qed.

Lemma from_nohash : forall regs0 regs m1 m s1,
  DI m1 m s1 -> HREGS regs -> KEEP regs0 regs -> fhash_ok s1 -> ds_lookahead s1 < 3 ->
  exists R M, DI m1 M (fst (f_rest s1)) /\ KEEP regs0 R
    /\ EXITS regs ((waddr! (AddrU.f_deflate_fast + 0x184)) : word) m R M (f_rest s1).
Proof.
  intros regs0 regs m1 m s1 HDI HRG HK (SI & Hl1 & H262 & HLM & HDO) Hl3.
  unfold f_rest. rewrite (st_hash_lo s1 Hl3) in HDO |- *. cbn [fst snd] in HDO |- *.
  unfold st_lmf in HDO |- *. replace (fl_cond s1 NIL) with false in HDO |- * by reflexivity.
  pose proof SI as [Sstr Ssl Slook Sih Shm Swm Shs Sml Sms Spl Spm Sma Sstrat Slazy Ssn Sse Swb Shb Spb Slh Slfc Sdfc].
  destruct (mlk_blk regs m1 m s1 HDI HRG Sml) as (R1 & Hms1 & HRG1 & A10 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  destruct (from_disp regs0 R1 m1 m s1 HDI HRG1 HK1 A10 HDO) as (R & M & HDI' & HK' & HX).
  exists R, M. split; [exact HDI'|]. split; [exact HK'|].
  exact (EXITS_pre _ _ _ _ _ _ _ _ _ Hms1 HX).
Qed.

(* ------------------------------------------------------------------ *)
(* One iteration of the loop, against f_body                           *)
(* ------------------------------------------------------------------ *)

Lemma trip : forall regs0 regs m1 m X,
  DI m1 m X -> HREGS regs -> KEEP regs0 regs -> fstep_ok FBSAFE ws hs X flush ->
  exists R M, DI m1 M (fst (f_body X flush)) /\ KEEP regs0 R
    /\ EXITS regs ((waddr! (AddrU.f_deflate_fast + 0x80)) : word) m R M (f_body X flush).
Proof.
  intros regs0 regs m1 m X HDI HRG HK (Hlk0 & Hfw & Hlk1 & HHASH).
  destruct (head_blk regs m1 m X HDI HRG Hlk0) as (R1 & Hms1 & HRG1 & HLO & A2 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  unfold DeflFast6u_1.head_pc in Hms1. unfold f_body.
  revert Hms1. destruct (Z.ltb_spec (ds_lookahead X) 262) as [Hlo|Hhi]; intros Hms1.
  - rewrite (st_fill_lo X flush Hlo) in Hlk1, HHASH |- *. cbn [fst snd] in Hlk1, HHASH |- *.
    destruct (HLO Hlo) as [B10 B1]. destruct (Hfw Hlo) as (Hfwf & Hwrap & HBS).
    destruct (call_fw R1 m1 m X ((waddr! (AddrU.f_deflate_fast + 0x90)) : word) HDI ltac:(retok) HBS Hfwf
                ltac:(rewrite MIN_LOOKAHEAD_eq; lia) Hwrap B1 A2 B10)
      as (R2 & M2 & Hms2 & HDI2 & _ & _ & C2 & _ & Hfr2).
    assert (HK2 : KEEP regs0 R2) by (keep_via HK1 Hfr2).
    assert (HRG2 : HREGS R2) by exact (HREGS_fw R1 R2 HRG1 Hfr2).
    revert Hlk1 HHASH HDI2. generalize (fill_window X). intros X1 Hlk1 HHASH HDI2.
    destruct (fillr_blk R2 m1 M2 X1 HDI2 HRG2 Hlk1) as (R3 & Hms3 & HRG3 & A10 & Hfr3).
    assert (HK3 : KEEP regs0 R3) by (keep_via HK2 Hfr3).
    assert (Hms13 : forall pc, msteps s6u_segs (mkst R2 ((waddr! (AddrU.f_deflate_fast + 0x90)) : word) M2 s6u_rom) (mkst R3 pc M2 s6u_rom) ->
                    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x80)) : word) m s6u_rom) (mkst R3 pc M2 s6u_rom)).
    { intros pc H. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact H]. }
    unfold DeflFast6u_1.fillr_pc in Hms3. unfold fill_out in HHASH |- *.
    revert Hms3 HHASH. destruct ((ds_lookahead X1 <? 262) && (flush =? 0)) eqn:NM; intros Hms3 HHASH; cbn [fst snd].
    + (* need_more *)
      destruct (ret0_blk R3 M2 ltac:(destruct HRG3 as (_ & W2 & _); exact W2)) as (R4 & Hms4 & Z10 & B2 & Hfr4).
      exists R4, M2. split; [exact HDI2|]. split; [keep_via HK3 Hfr4|].
      unfold EXITS. cbn [snd bs_code]. split; [exact Z10|]. split; [exact B2|].
      eapply msteps_trans; [apply Hms13; exact Hms3 | exact Hms4].
    + destruct (Z.eqb_spec (ds_lookahead X1) 0) as [Hz1|Hnz1]; cbn [fst snd].
      * (* the loop breaks *)
        exists R3, M2. split; [exact HDI2|]. split; [exact HK3|].
        unfold EXITS. cbn [snd]. split; [exact HRG3 | apply Hms13; exact Hms3].
      * specialize (HHASH eq_refl).
        revert Hms3. destruct (Z.ltb_spec (ds_lookahead X1) 3) as [L3|L3]; intros Hms3.
        -- destruct (from_nohash regs0 R3 m1 M2 X1 HDI2 HRG3 HK3 HHASH L3) as (R' & M & A & B & C).
           exists R', M. split; [exact A|]. split; [exact B|].
           exact (EXITS_pre _ _ _ _ _ _ _ _ _ ltac:(apply Hms13; exact Hms3) C).
        -- destruct (from_ins regs0 R3 m1 M2 X1 HDI2 HRG3 HK3 HHASH L3) as (R' & M & A & B & C).
           exists R', M. split; [exact A|]. split; [exact B|].
           exact (EXITS_pre _ _ _ _ _ _ _ _ _ ltac:(apply Hms13; exact Hms3) C).
  - rewrite (st_fill_hi X flush Hhi) in Hlk1, HHASH |- *. cbn [fst snd] in Hlk1, HHASH |- *.
    destruct (from_ins regs0 R1 m1 m X HDI HRG1 HK1 (HHASH eq_refl) ltac:(lia)) as (R' & M & A & B & C).
    exists R', M. split; [exact A|]. split; [exact B|].
    exact (EXITS_pre _ _ _ _ _ _ _ _ _ Hms1 C).
Qed.

(*NEXT*)

End Walk.
End FXG.
