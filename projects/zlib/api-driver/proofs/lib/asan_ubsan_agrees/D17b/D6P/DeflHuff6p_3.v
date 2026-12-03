(*            (P deflate_huff,           ): deflate_huff on the dsl PLAIN image (D6P), the composition; the P twin of
            's D6U/DeflHuff6p_3, by                   The flush-block arms (the loop's FLUSH_BLOCK(s, 0) and the tail's
   FLUSH_BLOCK(s, 1) / (s, 0), each with flush_pending inlined:        's DeflSlow6_9p fp_seq on the DKH kit), one loop
   iteration against [h_body], the loop by fuel induction against [deflate_huff_loop], the tail against
   [deflate_tail], and the top theorem [deflate_huff_run6p_ok] (the lz contract at frame DHUFF_FRAME6p under
   [huff_safe6p]). Callees through DeflCall6p (call_fb / call_fw) and DeflKit6p (call_bits / call_mc / fp_finish). *)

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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require FillWin6D_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import DeflSlow6_1p DeflSlow6_2p DeflSlow6_3p DeflSlow6_5p DeflSlow6_6p DeflSlow6_Mp.
(* the generic (K, FR) kit last: its region / DI lemmas shadow DeflSlow6_1p's slow-frame ones of the same names *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p
  Lmatch6_runp FillWin6Ap FillWin6Dp DeflBlkApi6p DeflKit6p DeflCall6p DeflHuff6p_M DeflHuff6p_1 DeflHuff6p_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require DeflSlow6_9p DeflSlow6_11p.   (* image-free wrap / pending facts of the flush steps and of fill_window (zlib 1.4, as D6U/DeflHuff6u_3) *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* deflate_huff's frame fits the shared call kit (DeflCall6p: FR + 208 <= K). *)
Lemma huff_kf : DHUFF_FR6p + 208 <= DHUFF_FRAME6p.
Proof. unfold DHUFF_FR6p, DHUFF_FRAME6p. lia. Qed.
Lemma huff_fr0 : 0 < DHUFF_FR6p.
Proof. unfold DHUFF_FR6p. lia. Qed.

(* the tail's model cases *)
Lemma htail_fin : forall s fl, fl = Z_FINISH ->
  deflate_tail s fl = (fst (flush_block s 1),
                       match snd (flush_block s 1) with
                       | Some bs => if negb (ds_pending (fst (flush_block s 1)) =? 0) || negb (ds_wrap (fst (flush_block s 1)) =? 0)
                                    then bs else finish_done
                       | None => finish_done end).
(* zlib 1.4 (                  , as       's D6U/DeflHuff6u_3.htail_fin): the model's 1.4 deflate_tail (STATEMENT
   CHANGE: the 1.3.1 shape is false for a raw stream's last block with nothing pending) *)
Proof.
  intros s fl ->. unfold deflate_tail. cbn [Z.eqb Z_FINISH Pos.eqb].
  destruct (flush_block s 1) as [s' [bs|]]; cbn [fst snd]; [destruct (negb _ || negb _)|]; reflexivity.
Qed.

(* the wrapper at the loop's break, for the 1.4 tail block (as D6U/DeflHuff6u_3 and D6P/DeflSlow6_11p.brk_wrap): the
   break comes out of the fill at lookahead 0, where hstep_ok gives rb_wrap, and fill_window keeps wrap *)
Lemma h_lit_nb : forall s, snd (h_lit s) <> LBreak.
Proof.
  intros s. unfold h_lit. destruct (ds_sym_next s + 3 =? ds_sym_end s); [destruct (snd (flush_block (hlit_st s) 0))|];
    cbn [snd]; discriminate.
Qed.

Lemma hbrk_wrap : forall FBSAFE ws hs X fl, hstep_ok FBSAFE ws hs X fl -> snd (h_body X fl) = LBreak ->
  0 <= ds_wrap (fst (h_body X fl)) < 2 ^ 31.
Proof.
  intros FBSAFE ws hs X fl (Hlk0 & Hfw & _ & _) H. unfold h_body in H |- *.
  destruct (Z.eq_dec (ds_lookahead X) 0) as [Z0|NZ].
  - rewrite (h_fill_z X fl Z0) in H |- *. cbn [fst snd] in H |- *. revert H.
    destruct (ds_lookahead (fill_window X) =? 0); cbn [fst snd]; intros H.
    + rewrite DeflSlow6_11p.fill_wrap.
      destruct (RbWrap6u.rb_wrap_cases _ (proj2 (Hfw Z0))) as [W|[W|W]]; rewrite W; lia.
    + exfalso. exact (h_lit_nb _ H).
  - rewrite (h_fill_nz X fl NZ) in H. cbn [fst snd] in H. exfalso. exact (h_lit_nb _ H).
Qed.

Lemma htail_none : forall s fl, fl <> Z_FINISH -> ds_sym_next s = 0 ->
  deflate_tail s fl = (s, block_done).
Proof.
  intros s fl Hf Hs. unfold deflate_tail. destruct (Z.eqb_spec fl Z_FINISH); [lia|].
  rewrite Hs. reflexivity.
Qed.

Lemma htail_fbt : forall s fl, fl <> Z_FINISH -> ds_sym_next s <> 0 ->
  deflate_tail s fl = (fst (flush_block s 0), match snd (flush_block s 0) with Some bs => bs | None => block_done end).
Proof.
  intros s fl Hf Hs. unfold deflate_tail. destruct (Z.eqb_spec fl Z_FINISH); [lia|].
  destruct (Z.eqb_spec (ds_sym_next s) 0); [lia|]. cbn [negb].
  destruct (flush_block s 0) as [s' [bs|]]; reflexivity.
Qed.

Lemma hcode_fin : forall (R : bvmap 5 word) (o : option block_state),
  getr R 10 = zw (match o with Some bs => bs_code bs | None => 3 end) ->
  getr R 10 = zw (bs_code (match o with Some bs => bs | None => finish_done end)).
Proof. intros R [bs|] H; exact H. Qed.
Lemma hcode_blk : forall (R : bvmap 5 word) (o : option block_state),
  getr R 10 = zw (match o with Some bs => bs_code bs | None => 1 end) ->
  getr R 10 = zw (bs_code (match o with Some bs => bs | None => block_done end)).
Proof. intros R [bs|] H; exact H. Qed.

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
Local Abbreviation SP := (sp - 80).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DHUFF_FRAME6p DHUFF_FR6p.
Hypothesis MEMCPY : memcpy_run6p.
Hypothesis MEMSET : memset_run6p.
Hypothesis ADLER : adler32_run6p ROM.
Hypothesis TFBITS : tr_flush_bits_run6p.
Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
Hypothesis TFB : tr_flush_block_run6p FBSAFE.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DHUFF_FRAME6p DHUFF_FR6p).

Let HL : ZRH6p DHUFF_FRAME6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_1.HREGS S flush sp).
Local Abbreviation HREGS_via3 := (DeflHuff6p_1.HREGS_via S flush sp).
Local Abbreviation TREGS := (DeflHuff6p_1.TREGS S sp).
Local Abbreviation FPR := (DeflSlow6_6p.FPR S p).
Local Abbreviation head_blk := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_1.head_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fillr_blk := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_1.fillr_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation lit_blk := (DeflHuff6p_1.lit_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fba_blk := (DeflHuff6p_1.fba_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fbb_blk := (DeflHuff6p_1.fbb_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fbc_blk := (DeflHuff6p_1.fbc_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fbd_blk := (DeflHuff6p_1.fbd_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fbe_blk := (DeflHuff6p_1.fbe_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation brk0_blk := (DeflHuff6p_2.brk0_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation brk_blk := (DeflHuff6p_2.brk_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fina_blk := (DeflHuff6p_2.fina_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fin4e_blk := (DeflHuff6p_2.fin4e_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fin0e_blk := (DeflHuff6p_2.fin0e_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fbbT_blk := (DeflHuff6p_2.fbbT_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fbcT_blk := (DeflHuff6p_2.fbcT_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fbdT_blk := (DeflHuff6p_2.fbdT_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_2.FRM sp).
Local Abbreviation FRM_keep := (DeflHuff6p_2.FRM_keep ROM mem S p zp ds flush ra sp HH).
Local Abbreviation pro_blk := (DeflHuff6p_2.pro_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation epi_blk := (DeflHuff6p_2.epi_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation call_fb := (DeflCall6p.call_fb ROM mem S p zp ds flush ra sp DHUFF_FRAME6p DHUFF_FR6p FBSAFE MEMCPY MEMSET TFB HH huff_kf huff_fr0).
Local Abbreviation call_fw := (DeflCall6p.call_fw ROM mem S p zp ds flush ra sp DHUFF_FRAME6p DHUFF_FR6p MEMCPY MEMSET ADLER HH huff_kf huff_fr0).
Local Abbreviation flush_ok := (flush_ok6p FBSAFE).
Local Abbreviation fb_bufp := (DeflSlow6_6p.fb_bufp p).
Local Abbreviation fb_len := DeflSlow6_6p.fb_len.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac hregs_via HRG Hfr := apply (HREGS_via3 _ _ _ HRG Hfr); reflexivity.
Local Ltac tregs_via HRG Hfr := apply (DeflHuff6p_1.TREGS_via S sp _ _ _ HRG Hfr); reflexivity.

(* ------------------------------------------------------------------ *)
(* The caller's registers deflate_huff never touches: gp, tp, s8 .. s11 (zlib 1.4: the plain deflate_huff saves only
   ra and s0 .. s7, so s8 joins the kept set; 1.3.1 also saved s8) *)
(* ------------------------------------------------------------------ *)

Definition KEEP (regs0 R : bvmap 5 word) : Prop :=
  getr R 3 = getr regs0 3 /\ getr R 4 = getr regs0 4 /\ getr R 24 = getr regs0 24 /\ getr R 25 = getr regs0 25
  /\ getr R 26 = getr regs0 26 /\ getr R 27 = getr regs0 27.

Lemma KEEP_via : forall regs0 R R' L,
  KEEP regs0 R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [3; 4; 24; 25; 26; 27]%bv = true -> KEEP regs0 R'.
Proof.
  intros regs0 R R' L (A3 & A4 & A24 & A25 & A26 & A27) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X3 & X4 & X24 & X25 & X26 & X27 & _).
  unfold KEEP. rewrite !Hfr by assumption. repeat split; assumption.
Qed.

Lemma KEEP_refl : forall regs, KEEP regs regs.
Proof. intros regs. unfold KEEP. repeat split; reflexivity. Qed.

Local Ltac keep_via HK Hfr := apply (KEEP_via _ _ _ _ HK Hfr); reflexivity.
Local Ltac retok := apply ret_ok_even; reflexivity.

Lemma avail_bound : forall m1 m X, DI m1 m X -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32.
Proof.
  intros m1 m X (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Eout & Hao & Hol)) & _).
  pose proof (wf_ao _ HWF). lia.
Qed.

Lemma di_sizes : forall m1 m X, DI m1 m X -> ds_w_size X = ws /\ ds_hash_size X = hs /\ ds_lit_bufsize X = lbs.
Proof. intros m1 m X (_ & _ & HS3). exact HS3. Qed.

Lemma HREGS_fbc : forall R R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS R -> (forall r : reg, reg_in r TFB_CLOB = false -> getr R' r = getr R r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS R'.
Proof. intros R R' H Hfr. hregs_via H Hfr. Qed.
Lemma HREGS_fw : forall R R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS R -> (forall r : reg, reg_in r c_clob = false -> getr R' r = getr R r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS R'.
Proof. intros R R' H Hfr. hregs_via H Hfr. Qed.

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
Proof.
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
  Proof.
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

Lemma HREGS_fb : forall R R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS R -> (forall r : reg, reg_in r FB_CLOB = false -> getr R' r = getr R r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS R'.
Proof. intros R R' H Hfr. hregs_via H Hfr. Qed.
Lemma HREGS_mc : forall R R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS R -> (forall r : reg, reg_in r memcpy_clob = false -> getr R' r = getr R r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS R'.
Proof. intros R R' H Hfr. hregs_via H Hfr. Qed.
Lemma TREGS_fb : forall R R', TREGS R -> (forall r : reg, reg_in r FB_CLOB = false -> getr R' r = getr R r) -> TREGS R'.
Proof. intros R R' H Hfr. tregs_via H Hfr. Qed.
Lemma TREGS_mc : forall R R', TREGS R -> (forall r : reg, reg_in r memcpy_clob = false -> getr R' r = getr R r) -> TREGS R'.
Proof. intros R R' H Hfr. tregs_via H Hfr. Qed.

(* the loop's site: strm in s7, the state in s2, the length in s3 (zlib 1.4; 1.3.1 also kept it in s8) *)
Lemma fp_seqL : forall regs0 regs m1 m X8,
  DI m1 m X8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS regs -> KEEP regs0 regs ->
  0 <= ds_strstart X8 <= 2 * ws ->
  (let X9 := set_block_start X8 (ds_strstart X8) in
   BINV PBL X9 /\ ds_pending (tr_flush_bits X9) <= PBL
   /\ let X10 := tr_flush_bits X9 in
      0 <= ds_pending X10 < 2 ^ 31 /\ 0 <= ds_pending_out X10 /\ ds_pending_out X10 + fp_len X10 <= PBL
      /\ 0 <= cs_total_out (ds_strm X10) < 2 ^ 64) ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_huff + 0x138)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_huff + 0x4c)) : word) M s6p_rom)
    /\ DI m1 M (let X10 := tr_flush_bits (set_block_start X8 (ds_strstart X8)) in
                if fp_len X10 =? 0 then X10 else fp_tail X10 (fp_len X10))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS R /\ KEEP regs0 R.
Proof.
  intros regs0.
  apply (fp_seq (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_1.HREGS S flush sp) 23%bv 18%bv 19%bv 19%bv ((waddr! (AddrP.f_deflate_huff + 0x138)) : word) ((waddr! (AddrP.f_deflate_huff + 0x150)) : word) ((waddr! (AddrP.f_deflate_huff + 0x174)) : word) ((waddr! (AddrP.f_deflate_huff + 0x4c)) : word) regs0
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
  (PCB = ((waddr! (AddrP.f_deflate_huff + 0x228)) : word) /\ PCC = ((waddr! (AddrP.f_deflate_huff + 0x240)) : word)
   /\ PCD = ((waddr! (AddrP.f_deflate_huff + 0x264)) : word) /\ PCE = ((waddr! (AddrP.f_deflate_huff + 0x2ac)) : word))
  \/ (PCB = ((waddr! (AddrP.f_deflate_huff + 0x2f0)) : word) /\ PCC = ((waddr! (AddrP.f_deflate_huff + 0x308)) : word)
      /\ PCD = ((waddr! (AddrP.f_deflate_huff + 0x32c)) : word) /\ PCE = ((waddr! (AddrP.f_deflate_huff + 0x374)) : word)) ->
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
Proof.
  intros PCB PCC PCD PCE HP regs0.
  assert (HCok : ret_ok PCC) by (destruct HP as [(_ & -> & _)|(_ & -> & _)]; retok).
  assert (HDok : ret_ok PCD) by (destruct HP as [(_ & _ & -> & _)|(_ & _ & -> & _)]; retok).
  apply (fp_seq (DeflHuff6p_1.TREGS S sp) 19%bv 9%bv 18%bv 18%bv PCB PCC PCD PCE regs0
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
(* The loop's FLUSH_BLOCK(s, 0): +0x108 -> loop head, or return need_more *)
(* ------------------------------------------------------------------ *)

Lemma from_fb : forall regs0 regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS regs -> KEEP regs0 regs -> getr regs 10 = zw (ds_strstart X) ->
  flush_ok X 0 ->
  exists R M,
    DI m1 M (fst (flush_block X 0)) /\ KEEP regs0 R
    /\ match snd (flush_block X 0) with
       | Some bs => msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_huff + 0x104)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_huff + 0x384)) : word) M s6p_rom)
                    /\ getr R 10 = zw (bs_code bs) /\ getr R 2 = zw SP
       | None => msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_huff + 0x104)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_huff + 0x58)) : word) M s6p_rom)
                 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS R
       end.
Proof.
  intros regs0 regs m1 m X HDI HRG HK Q10 HFO.
  pose proof (di_sizes _ _ _ HDI) as (Ews & Ehs & Elbs). pose proof (wf_wsz _ HWF) as Wws.
  pose proof HFO as HFO'. unfold flush_ok6p in HFO'. rewrite Elbs, Ews in HFO'.
  destruct HFO' as (_ & _ & Hsb & Hbs & Hstr & Hs31 & _ & Hstr8 & HREST).
  destruct (fba_blk regs m1 m X HDI HRG Q10 ltac:(lia) ltac:(lia)) as (R1 & Hms1 & HRG1 & A10 & A11 & A12 & A13 & A1 & A2 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  destruct (call_fb_at regs0 R1 m1 m X ((waddr! (AddrP.f_deflate_huff + 0x138)) : word) 0 HDI HK1 ltac:(retok) HFO ltac:(lia) A10 A11 A12 A13 A2 A1)
    as (R2 & m2 & Hms2 & HDI2 & HK2 & Hfr2).
  assert (HRG2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS R2) by exact (HREGS_fbc _ _ HRG1 Hfr2).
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
(* The tail's FLUSH_BLOCK(s, 1) (Z_FINISH) and FLUSH_BLOCK(s, 0), from the _tr_flush_block call to +0x388 *)
(* ------------------------------------------------------------------ *)

Lemma from_fbt : forall regs0 regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS regs -> KEEP regs0 regs ->
  getr regs 10 = zw S -> getr regs 11 = zw (fb_bufp X) -> getr regs 12 = zw (fb_len X) ->
  getr regs 13 = zw 1 -> getr regs 1 = ((waddr! (AddrP.f_deflate_huff + 0x228)) : word) ->
  flush_ok X 1 ->
  0 <= ds_wrap X < 2 ^ 31 ->
  exists R M,
    DI m1 M (fst (flush_block X 1)) /\ KEEP regs0 R
    /\ msteps DPImg.psegs (mkst regs ((waddr! AddrP.f__tr_flush_block) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_huff + 0x384)) : word) M s6p_rom)
    /\ getr R 10 = zw (match snd (flush_block X 1) with
                       | Some bs => if negb (ds_pending (fst (flush_block X 1)) =? 0) || negb (ds_wrap (fst (flush_block X 1)) =? 0) then bs_code bs else 3
                       | None => 3 end)
    /\ getr R 2 = zw SP.
Proof.
  intros regs0 regs m1 m X HDI HRG HK A10 A11 A12 A13 A1 HFO.
  pose proof (di_sizes _ _ _ HDI) as (Ews & Ehs & Elbs). pose proof (wf_wsz _ HWF) as Wws.
  pose proof HFO as HFO'. unfold flush_ok6p in HFO'. rewrite Elbs, Ews in HFO'.
  destruct HFO' as (_ & _ & Hsb & Hbs & Hstr & Hs31 & _ & Hstr8 & HREST).
  pose proof HRG as (P8 & P2 & _).
  destruct (call_fb_at regs0 regs m1 m X ((waddr! (AddrP.f_deflate_huff + 0x228)) : word) 1 HDI HK ltac:(retok) HFO ltac:(lia) A10 A11 A12 A13 P2 A1)
    as (R2 & m2 & Hms2 & HDI2 & HK2 & Hfr2).
  assert (HRG2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS R2) by exact (HREGS_fbc _ _ HRG Hfr2).
  rewrite flush_block_fst, flush_block_snd, flush_block_fst, flush_block_only_eq. cbv zeta.
  replace (negb (1 =? 0)) with true by reflexivity.
  (* zlib 1.4 (                  ; STATEMENT CHANGE as D6U/DeflHuff6u_3.from_fbt): the 1.4 tail block (fin4e_blk)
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
  destruct (fp_seqT ((waddr! (AddrP.f_deflate_huff + 0x228)) : word) ((waddr! (AddrP.f_deflate_huff + 0x240)) : word) ((waddr! (AddrP.f_deflate_huff + 0x264)) : word) ((waddr! (AddrP.f_deflate_huff + 0x2ac)) : word)
              ltac:(left; repeat split; reflexivity) regs0 R2 m1 m2 X8 HDI2 (DeflHuff6p_1.HREGS_TREGS _ _ _ _ HRG2) HK2 Hstr8 HREST)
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
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS regs -> KEEP regs0 regs ->
  getr regs 10 = zw S -> getr regs 11 = zw (fb_bufp X) -> getr regs 12 = zw (fb_len X) ->
  getr regs 13 = zw 0 -> getr regs 1 = ((waddr! (AddrP.f_deflate_huff + 0x2f0)) : word) ->
  flush_ok X 0 ->
  exists R M,
    DI m1 M (fst (flush_block X 0)) /\ KEEP regs0 R
    /\ msteps DPImg.psegs (mkst regs ((waddr! AddrP.f__tr_flush_block) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_huff + 0x384)) : word) M s6p_rom)
    /\ getr R 10 = zw (match snd (flush_block X 0) with Some bs => bs_code bs | None => 1 end)
    /\ getr R 2 = zw SP.
Proof.
  intros regs0 regs m1 m X HDI HRG HK A10 A11 A12 A13 A1 HFO.
  pose proof (di_sizes _ _ _ HDI) as (Ews & Ehs & Elbs). pose proof (wf_wsz _ HWF) as Wws.
  pose proof HFO as HFO'. unfold flush_ok6p in HFO'. rewrite Elbs, Ews in HFO'.
  destruct HFO' as (_ & _ & Hsb & Hbs & Hstr & Hs31 & _ & Hstr8 & HREST).
  pose proof HRG as (P8 & P2 & _).
  destruct (call_fb_at regs0 regs m1 m X ((waddr! (AddrP.f_deflate_huff + 0x2f0)) : word) 0 HDI HK ltac:(retok) HFO ltac:(lia) A10 A11 A12 A13 P2 A1)
    as (R2 & m2 & Hms2 & HDI2 & HK2 & Hfr2).
  assert (HRG2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS R2) by exact (HREGS_fbc _ _ HRG Hfr2).
  rewrite flush_block_fst, flush_block_snd, flush_block_fst, flush_block_only_eq. cbv zeta.
  replace (negb (0 =? 0)) with false by reflexivity.
  revert Hstr8 HREST HDI2.
  generalize (tr_flush_block X (if 0 <=? ds_block_start X then Some (wrap32 (ds_block_start X)) else None) (wrap64 (ds_strstart X - ds_block_start X)) 0).
  intros X8 Hstr8 HREST HDI2.
  destruct (fp_seqT ((waddr! (AddrP.f_deflate_huff + 0x2f0)) : word) ((waddr! (AddrP.f_deflate_huff + 0x308)) : word) ((waddr! (AddrP.f_deflate_huff + 0x32c)) : word) ((waddr! (AddrP.f_deflate_huff + 0x374)) : word)
              ltac:(right; repeat split; reflexivity) regs0 R2 m1 m2 X8 HDI2 (DeflHuff6p_1.HREGS_TREGS _ _ _ _ HRG2) HK2 Hstr8 HREST)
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
(* One iteration of the loop, against h_body                           *)
(* ------------------------------------------------------------------ *)

Definition EXITS (regs : bvmap 5 word) (pc : word) (m : word -> option byte)
           (R : bvmap 5 word) (M : word -> option byte) (r : deflate_state * loop_out) : Prop :=
  match snd r with
  | LCont => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS R /\ msteps DPImg.psegs (mkst regs pc m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_huff + 0x58)) : word) M s6p_rom)
  | LBreak => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS R /\ flush <> 0
              /\ msteps DPImg.psegs (mkst regs pc m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_huff + 0x1c0)) : word) M s6p_rom)
  | LRet bs => getr R 10 = zw (bs_code bs) /\ getr R 2 = zw SP
               /\ msteps DPImg.psegs (mkst regs pc m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_huff + 0x384)) : word) M s6p_rom)
  end.

Lemma EXITS_pre : forall regs regs' (pc pc' : word) m m' R M r,
  msteps DPImg.psegs (mkst regs pc m s6p_rom) (mkst regs' pc' m' s6p_rom) ->
  EXITS regs' pc' m' R M r -> EXITS regs pc m R M r.
Proof.
  intros regs regs' pc pc' m m' R M [X o] Hms HE. unfold EXITS in *. cbn [fst snd] in *.
  destruct o as [| |bs].
  - destruct HE as (A & B). split; [exact A | eapply msteps_trans; [exact Hms | exact B]].
  - destruct HE as (A & A' & B). split; [exact A|]. split; [exact A' | eapply msteps_trans; [exact Hms | exact B]].
  - destruct HE as (A & A' & B). split; [exact A|]. split; [exact A' | eapply msteps_trans; [exact Hms | exact B]].
Qed.

(* the literal step from +0x64, then the loop's flush when the symbol buffer is full *)
Lemma from_lit : forall regs0 regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS regs -> KEEP regs0 regs -> hlit_ok FBSAFE ws X ->
  exists R M, DI m1 M (fst (h_lit X)) /\ KEEP regs0 R /\ EXITS regs ((waddr! (AddrP.f_deflate_huff + 0x70)) : word) m R M (h_lit X).
Proof.
  intros regs0 regs m1 m X HDI HRG HK (Hs0 & Hl1 & Hsl & Hsn0 & Hsn3 & Hse & Hwb & Hfc & HFB).
  pose proof (di_sizes _ _ _ HDI) as (Ews & Ehs & Elbs).
  destruct (lit_blk regs m1 m X HDI HRG Hs0 Hl1 Hsl Hsn0 ltac:(lia) Hse Hwb Hfc) as (R1 & M1 & Hms1 & HDI1 & HRG1 & A10 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  unfold h_lit. unfold DeflHuff6p_1.lit_pc in Hms1.
  revert Hms1. destruct (Z.eqb_spec (ds_sym_next X + 3) (ds_sym_end X)) as [Hbf|Hnbf]; intros Hms1.
  - assert (Q10 : getr R1 10 = zw (ds_strstart (hlit_st X))) by (rewrite A10; reflexivity).
    destruct (from_fb regs0 R1 m1 M1 (hlit_st X) HDI1 HRG1 HK1 Q10 (HFB Hbf)) as (R & M & HDI' & HK' & HX).
    (* generalize the whole pair first: a cbn over [fst (flush_block ..)] makes the kernel evaluate flush_block *)
    revert HDI' HX. destruct (flush_block (hlit_st X) 0) as [X2 o]. intros HDI' HX. cbn [fst snd] in HDI', HX |- *.
    exists R, M. destruct o as [bs|]; cbn [fst snd].
    + split; [exact HDI'|]. split; [exact HK'|]. unfold EXITS. cbn [snd].
      destruct HX as (Hms & B10 & B2). split; [exact B10|]. split; [exact B2|]. eapply msteps_trans; [exact Hms1 | exact Hms].
    + split; [exact HDI'|]. split; [exact HK'|]. unfold EXITS. cbn [snd].
      destruct HX as (Hms & HRG'). split; [exact HRG'|]. eapply msteps_trans; [exact Hms1 | exact Hms].
  - exists R1, M1. cbn [fst snd]. split; [exact HDI1|]. split; [exact HK1|].
    unfold EXITS. cbn [snd]. split; [exact HRG1 | exact Hms1].
Qed.

Lemma trip : forall regs0 regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS regs -> KEEP regs0 regs -> hstep_ok FBSAFE ws hs X flush ->
  exists R M, DI m1 M (fst (h_body X flush)) /\ KEEP regs0 R
    /\ EXITS regs ((waddr! (AddrP.f_deflate_huff + 0x58)) : word) m R M (h_body X flush).
Proof.
  intros regs0 regs m1 m X HDI HRG HK (Hlk0 & Hfw & Hlk1 & HLIT).
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.head_blk regs m1 m X HDI HRG Hlk0) as (R1 & Hms1 & HRG1 & HLO & A2 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  unfold DeflHuff6p_1.head_pc in Hms1. unfold h_body.
  revert Hms1. destruct (Z.eqb_spec (ds_lookahead X) 0) as [Hz|Hnz]; intros Hms1.
  - rewrite (h_fill_z X flush Hz) in Hlk1, HLIT |- *. cbn [fst snd] in Hlk1, HLIT |- *.
    destruct (HLO Hz) as [B10 B1]. destruct (Hfw Hz) as (Hfwf & Hwrap).
    destruct (call_fw R1 m1 m X ((waddr! (AddrP.f_deflate_huff + 0x68)) : word) HDI ltac:(retok) Hfwf
                ltac:(rewrite MIN_LOOKAHEAD_eq; lia) Hwrap B1 A2 B10)
      as (R2 & M2 & Hms2 & HDI2 & _ & C2 & _ & Hfr2).
    assert (HK2 : KEEP regs0 R2) by (keep_via HK1 Hfr2).
    assert (HRG2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS R2) by exact (HREGS_fw R1 R2 HRG1 Hfr2).
    revert Hlk1 HLIT HDI2. generalize (fill_window X). intros X1 Hlk1 HLIT HDI2.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.fillr_blk R2 m1 M2 X1 HDI2 HRG2 Hlk1) as (R3 & Hms3 & HRG3 & Hfr3).
    assert (HK3 : KEEP regs0 R3) by (keep_via HK2 Hfr3).
    assert (Hms13 : forall pc, msteps DPImg.psegs (mkst R2 ((waddr! (AddrP.f_deflate_huff + 0x68)) : word) M2 s6p_rom) (mkst R3 pc M2 s6p_rom) ->
                    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_huff + 0x58)) : word) m s6p_rom) (mkst R3 pc M2 s6p_rom)).
    { intros pc H. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact H]. }
    unfold DeflHuff6p_1.fillr_pc in Hms3.
    revert Hms3 HLIT. destruct (Z.eqb_spec (ds_lookahead X1) 0) as [Hz1|Hnz1]; intros Hms3 HLIT; cbn [fst snd].
    + destruct (Z.eqb_spec flush 0) as [F0|F0].
      * destruct (brk0_blk R3 M2 HRG3 F0) as (R4 & Hms4 & HRG4 & Z10 & Hfr4).
        exists R4, M2. split; [exact HDI2|]. split; [keep_via HK3 Hfr4|].
        unfold EXITS. cbn [snd bs_code]. split; [exact Z10|]. split; [destruct HRG4 as (_ & W2 & _); exact W2|].
        eapply msteps_trans; [apply Hms13; exact Hms3 | exact Hms4].
      * exists R3, M2. split; [exact HDI2|]. split; [exact HK3|].
        unfold EXITS. cbn [snd]. split; [exact HRG3|]. split; [exact F0 | apply Hms13; exact Hms3].
    + destruct (from_lit regs0 R3 m1 M2 X1 HDI2 HRG3 HK3 (HLIT eq_refl)) as (R' & M & A & B & C).
      exists R', M. split; [exact A|]. split; [exact B|].
      exact (EXITS_pre _ _ _ _ _ _ _ _ _ ltac:(apply Hms13; exact Hms3) C).
  - rewrite (h_fill_nz X flush Hnz) in Hlk1, HLIT |- *. cbn [fst snd] in Hlk1, HLIT |- *.
    destruct (from_lit regs0 R1 m1 m X HDI HRG1 HK1 (HLIT eq_refl)) as (R' & M & A & B & C).
    exists R', M. split; [exact A|]. split; [exact B|].
    exact (EXITS_pre _ _ _ _ _ _ _ _ _ Hms1 C).
Qed.

(* ------------------------------------------------------------------ *)
(* The loop, by fuel                                                   *)
(* ------------------------------------------------------------------ *)

Definition LEXIT (regs : bvmap 5 word) (pc : word) (m : word -> option byte)
           (R : bvmap 5 word) (M : word -> option byte) (r : deflate_state * option block_state) : Prop :=
  match snd r with
  | None => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS R /\ flush <> 0 /\ 0 <= ds_wrap (fst r) < 2 ^ 31
            /\ msteps DPImg.psegs (mkst regs pc m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_huff + 0x1c0)) : word) M s6p_rom)
  | Some bs => getr R 10 = zw (bs_code bs) /\ getr R 2 = zw SP
               /\ msteps DPImg.psegs (mkst regs pc m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_huff + 0x384)) : word) M s6p_rom)
  end.

Lemma loop_run : forall n regs0 regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS regs -> KEEP regs0 regs -> hloop_ok FBSAFE ws hs n X flush ->
  exists R M, DI m1 M (fst (deflate_huff_loop n X flush)) /\ KEEP regs0 R
    /\ LEXIT regs ((waddr! (AddrP.f_deflate_huff + 0x58)) : word) m R M (deflate_huff_loop n X flush).
Proof.
  induction n as [|n IH]; intros regs0 regs m1 m X HDI HRG HK HLO; [destruct HLO|].
  rewrite hloop_ok_S in HLO. destruct HLO as [HTO HLO]. rewrite hloop_step.
  destruct (trip regs0 regs m1 m X HDI HRG HK HTO) as (R1 & M1 & HDI1 & HK1 & HX1).
  (* 1.4 (       , as       's D6U/DeflHuff6u_3): the break's wrapper range goes to the tail (LEXIT's new conjunct;
     STATEMENT CHANGE) *)
  pose proof (hbrk_wrap _ _ _ _ _ HTO) as Hbw.
  unfold EXITS in HX1. revert HLO HDI1 HX1 Hbw. generalize (fst (h_body X flush)). intros X' HLO HDI1 HX1 Hbw.
  destruct (snd (h_body X flush)) as [| |bs].
  - destruct HX1 as (HRG1 & Hms1).
    destruct (IH regs0 R1 m1 M1 X' HDI1 HRG1 HK1 HLO) as (R & M & HDI' & HK' & HX').
    exists R, M. split; [exact HDI'|]. split; [exact HK'|].
    unfold LEXIT in *. destruct (snd (deflate_huff_loop n X' flush)) as [bs|].
    + destruct HX' as (A & B & C). split; [exact A|]. split; [exact B|]. eapply msteps_trans; [exact Hms1 | exact C].
    + destruct HX' as (A & B & W & C). split; [exact A|]. split; [exact B|]. split; [exact W|]. eapply msteps_trans; [exact Hms1 | exact C].
  - exists R1, M1. split; [exact HDI1|]. split; [exact HK1|]. unfold LEXIT. cbn [fst snd].
    destruct HX1 as (A & B & C). split; [exact A|]. split; [exact B|]. split; [exact (Hbw eq_refl) | exact C].
  - exists R1, M1. split; [exact HDI1|]. split; [exact HK1|]. exact HX1.
Qed.

(* ------------------------------------------------------------------ *)
(* The tail: insert := 0, then the last flush                          *)
(* ------------------------------------------------------------------ *)

Lemma tail_run : forall regs0 regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflHuff6p_3.FXG.Walk.HREGS regs -> KEEP regs0 regs -> flush <> 0 -> 0 <= ds_wrap X < 2 ^ 31 -> htail_ok FBSAFE X flush ->
  exists R M, DI m1 M (fst (deflate_tail (set_insert X 0) flush)) /\ KEEP regs0 R
    /\ msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_huff + 0x1c0)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_huff + 0x384)) : word) M s6p_rom)
    /\ getr R 10 = zw (bs_code (snd (deflate_tail (set_insert X 0) flush))) /\ getr R 2 = zw SP.
Proof.
  intros regs0 regs m1 m X HDI HRG HK F0 HWX HT. unfold htail_ok in HT. cbv zeta in HT.
  destruct HT as (Hstr & Hbs & Hsn & HFIN & HFBT).
  destruct (brk_blk regs m1 m X HDI HRG F0 Hstr
              ltac:(change (ds_block_start (set_insert X 0)) with (ds_block_start X) in Hbs; lia))
    as (R1 & M1 & Hms1 & HDI1 & HRG1 & Hfin & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  unfold DeflHuff6p_2.brk_pc in Hms1.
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
    unfold DeflHuff6p_2.fina_pc in Hms4.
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

Lemma DI_fin : forall m1 m X, DI m1 m X -> agree_out [(sp - 80, 80)] mem m1 ->
  ZR6p m S p zp X /\ agree_out (ZRFo DHUFF_FRAME6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m /\ rod6p m /\ ROM m
  /\ (forall x, mem x <> None -> m x <> None)
  /\ lzk ds X.
Proof.
  intros m1 m X (HB & HR & HS3) Hag1.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  assert (HagO : agree_out (ZRFo DHUFF_FRAME6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m).
  { eapply agree_out_trans.
    - eapply agree_out_weaken; [exact Hag1|]. unfold ZRFo, DHUFF_FRAME6p. cbn [in_franges]. intros x Hx. lia.
    - eapply agree_out_weaken; [exact HAG|]. unfold DeflKit6p.GDo, ZRFo, DHUFF_FRAME6p, DHUFF_FR6p, ds6p_SIZE, zsl_SIZE. cbn [in_franges]. intros x Hx. lia. }
  split; [| split; [exact HagO | split; [exact HRC | split; [exact HRD | split; [exact HGR0|]]]]].
  - unfold ZR6p, ds6p_windowA, ds6p_prevA, ds6p_headA, ds6p_arrays. repeat (split; [assumption|]). exact Zo.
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

Local Ltac reg_is r E k :=
  let Er := fresh "Er" in
  assert (Er : r = k) by (apply bv_eq; unfold bv_eqb in E; apply Z.eqb_eq in E; exact E); subst r.

Lemma reg_frame_fin : forall (R4 R3 regs : bvmap 5 word),
  getr R4 2 = getr regs 2 ->
  (forall r : reg, reg_in r [1; 8; 9; 18; 19; 20; 21; 22; 23]%bv = true -> getr R4 r = getr regs r) ->
  (forall r : reg, reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23]%bv = false -> getr R4 r = getr R3 r) ->
  KEEP regs R3 ->
  forall r : reg, reg_in r LZ_CLOB = false -> getr R4 r = getr regs r.
Proof.
  intros R4 R3 regs H2 Hrest Hfr (K3 & K4 & K24 & K25 & K26 & K27) r Hr.
  pose proof (u5_range r) as Ur.
  destruct (reg_in r [1; 8; 9; 18; 19; 20; 21; 22; 23]%bv) eqn:E1; [exact (Hrest r E1)|].
  destruct (bv_eqb r 2) eqn:E2; [reg_is r E2 (2%bv : reg); exact H2|].
  assert (E3 : reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23]%bv = false).
  { cbn [reg_in] in E1 |- *. rewrite E2. rewrite Bool.orb_false_l. exact E1. }
  rewrite (Hfr r E3).
  destruct (bv_eqb r 0) eqn:E0; [reg_is r E0 (0%bv : reg); reflexivity|].
  destruct (bv_eqb r 3) eqn:Q3; [reg_is r Q3 (3%bv : reg); exact K3|].
  destruct (bv_eqb r 4) eqn:Q4; [reg_is r Q4 (4%bv : reg); exact K4|].
  destruct (bv_eqb r 24) eqn:Q24; [reg_is r Q24 (24%bv : reg); exact K24|].
  destruct (bv_eqb r 25) eqn:Q25; [reg_is r Q25 (25%bv : reg); exact K25|].
  destruct (bv_eqb r 26) eqn:Q26; [reg_is r Q26 (26%bv : reg); exact K26|].
  destruct (bv_eqb r 27) eqn:Q27; [reg_is r Q27 (27%bv : reg); exact K27|].
  exfalso. unfold LZ_CLOB in Hr. cbn [reg_in] in Hr, E1, E3. unfold bv_eqb in *.
  bvlits. lia.
Qed.

Theorem deflate_huff_run : forall regs,
  huff_safe6p FBSAFE ds flush ->
  getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate_huff) : word) mem s6p_rom) (mkst R ra m' s6p_rom)
    /\ ZR6p m' S p zp (fst (deflate_huff ds flush))
    /\ getr R 10 = zw (bs_code (snd (deflate_huff ds flush)))
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out (ZRFo DHUFF_FRAME6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_huff ds flush))))))) mem m'
    /\ rod6p m'
    /\ ROM m'
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ lzk ds (fst (deflate_huff ds flush)).
Proof.
  intros regs (HLO & HTL) P10 P11 P2 P1.
  rewrite deflate_huff_eq.
  revert HLO HTL. generalize (lz_fuel ds). intros n HLO HTL.
  destruct (pro_blk regs P10 P11 P2 P1) as (R0 & M0 & Hms0 & HDI0 & HFRM & HRG0 & Hfr0 & Hag0).
  assert (HK0 : KEEP regs R0) by (apply (KEEP_via regs regs R0 _ (KEEP_refl regs) Hfr0); reflexivity).
  destruct (loop_run n regs R0 M0 M0 ds HDI0 HRG0 HK0 HLO) as (R3 & M3 & HDI3 & HK3 & HX3).
  unfold LEXIT in HX3.
  revert HTL HDI3 HX3. generalize (fst (deflate_huff_loop n ds flush)). intros XL HTL HDI3 HX3.
  assert (FIN : forall R M X (code : Z),
            DI M0 M X -> KEEP regs R -> getr R 10 = zw code -> getr R 2 = zw SP ->
            msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate_huff) : word) mem s6p_rom) (mkst R ((waddr! (AddrP.f_deflate_huff + 0x384)) : word) M s6p_rom) ->
            exists R' m',
              msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate_huff) : word) mem s6p_rom) (mkst R' ra m' s6p_rom)
              /\ ZR6p m' S p zp X /\ getr R' 10 = zw code /\ getr R' 2 = zw sp
              /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R' r = getr regs r)
              /\ agree_out (ZRFo DHUFF_FRAME6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m' /\ rod6p m' /\ ROM m'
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
  destruct (snd (deflate_huff_loop n ds flush)) as [bs|].
  - destruct HX3 as (A10 & A2 & Hms3). cbn [fst snd].
    exact (FIN R3 M3 XL (bs_code bs) HDI3 HK3 A10 A2 ltac:(eapply msteps_trans; [exact Hms0 | exact Hms3])).
  - destruct HX3 as (HRG3 & F0 & HW3 & Hms3).
    destruct (tail_run regs R3 M0 M3 XL HDI3 HRG3 HK3 F0 HW3 HTL) as (R4 & M4 & HDI4 & HK4 & Hms4 & A10 & A2).
    exact (FIN R4 M4 _ _ HDI4 HK4 A10 A2 ltac:(eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms3 | exact Hms4])).
Qed.

End Walk.

(* ------------------------------------------------------------------ *)
(* The lz contract                                                     *)
(* ------------------------------------------------------------------ *)

Theorem deflate_huff_run6p_ok :
  forall (ROM : (word -> option byte) -> Prop) (FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop),
    memcpy_run6p -> memset_run6p -> adler32_run6p ROM -> tr_flush_bits_run6p -> tr_flush_block_run6p FBSAFE ->
    rom_local6p ROM ->
    deflate_huff_run6p ROM (fun ds flush => DWF ds /\ huff_safe6p FBSAFE ds flush).
Proof.
  intros ROM FBSAFE MEMCPY MEMSET ADLER TFBITS TFB HRL.
  unfold deflate_huff_run6p, lz_contract6p.
  intros mem S p zp ds flush ra sp regs HL Hret HZR HROM [HWF HSAFE] Hfl P10 P11 P2 P1.
  assert (HKK : 0 <= DHUFF_FR6p <= DHUFF_FRAME6p) by (unfold DHUFF_FRAME6p, DHUFF_FR6p; lia).
  destruct (deflate_huff_run ROM mem S p zp ds flush ra sp
              {| dsh_L := HL; dsh_ret := Hret; dsh_zr := HZR; dsh_flush := Hfl; dsh_wf := HWF; dsh_rom := HROM; dsh_roml := HRL;
                 dsh_K := HKK |}
              MEMCPY MEMSET ADLER TFBITS FBSAFE TFB
              regs HSAFE P10 P11 P2 P1)
    as (R & m' & Hms & HZ & A10 & A2 & Hfr & Hag & Hrc & Hrd & Hgr & Hk).
  exists R, m'. unfold A6P_DEFLATE_HUFF. replace (zw AddrP.f_deflate_huff) with ((waddr! AddrP.f_deflate_huff) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZ|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr | exact Hk].
Qed.
End FXG.
