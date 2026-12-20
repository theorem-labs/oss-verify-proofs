(*         P2-B: J6U/ICall6B on the plain image (                    ). *)
(* sizeof_args: 7160 -> 7176 (zl14-85kb) *)
(*         P2-B: J6U/ICall6B.v ported to the plain image by renames (                ). *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Frame Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead STower.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun InflateInvApi InflateInvLoop InflateInvCall InflateRc InflateCall HarnessKit HarnessFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInvW.   (* E9z window (      ): WCL *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import Callee6ip.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import UpdWin6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import Infl6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import Infl6Bp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import Infl6Cp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import IRep6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import ITok6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import ICall6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U Require Import InflInvC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U Require Import InflCallC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflatePadObliv.   (*        PAD_OBLIV *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import ZlibStmtBase ExSmallIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import FlGen6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import FlInf6p.   (* [comment removed for export] *)
Import InflLv Infl6A.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation RSX := DPImg.psegs.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(* [comment removed for export] *)
Lemma zb_store : forall (R : bvmap 5 word) (M : word -> option byte) (S w : Z),
  getr R 10 = zw w -> getr R 19 = zw S -> 0 < w < 2 ^ 63 -> 0 < S -> S + 7176 < 2 ^ 63 -> mapped M S 7176 ->
  exists R',
    msteps DPImg.psegs (mkst R (Z_to_bv 64 pc6p_zb) M s6p_rom)
           (mkst R' (Z_to_bv 64 pc6p_uwj) (wbytes M (zw (S + 88)) (Z_to_le_bytes 8 w)) s6p_rom)
    /\ (forall rg, getr R' rg = getr R rg).
Proof.
  intros R M S w G10 G19 Hw HS0 HS1 MS. unfold mapped in *.
  symex DPImg.psegs (CFG [] [] [] [pc6p_uwj] []) 4%nat [false]
    NoReads [(10, EVar 32%nat); (19, EVar 33%nat)] [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63)]
    NoRegions [w; S] NoVals F0 F0'
    (mkst R (Z_to_bv 64 pc6p_zb) M s6p_rom) R' HR' Hfr Hms.
  exists R'. split; [by_run Hms|]. intros rg; apply Hfr; reflexivity.
Qed.

Lemma rdn_pointwise : forall segs mem n (a : word) bs,
  length bs = n ->
  bv_unsigned a + Z.of_nat n <= 2 ^ 64 ->
  (forall j, (j < n)%nat -> mem (Z_to_bv 64 (bv_unsigned a + Z.of_nat j)) = Some (nth j bs (Z_to_bv 8 0))) ->
  rdn segs mem a n = Some bs.
Proof.
  intros segs mem n. induction n as [|n IH]; intros a bs Hlen Hnw Hpt.
  - destruct bs; [reflexivity | cbn in Hlen; lia].
  - destruct bs as [|b bs']; [cbn in Hlen; lia|]. cbn in Hlen.
    cbn [rdn].
    pose proof (Hpt 0%nat ltac:(lia)) as H0. cbn [nth Z.of_nat] in H0.
    rewrite Z.add_0_r, Z_to_bv_bv_unsigned in H0. rewrite H0.
    destruct n as [|n'].
    + destruct bs'; [reflexivity | cbn in Hlen; lia].
    + assert (Hu1 : bv_unsigned (a + 1) = bv_unsigned a + 1) by (apply u_add1; lia).
      rewrite (IH (a + 1)%bv bs'); [reflexivity | lia | lia |].
      intros j Hj. rewrite Hu1.
      replace (bv_unsigned a + 1 + Z.of_nat j) with (bv_unsigned a + Z.of_nat (S j)) by lia.
      rewrite (Hpt (S j)) by lia. reflexivity.
Qed.

(* The byte at address a (0 where unmapped), and the grant's block read as the window contents. *)
Definition mbyte (m : word -> option byte) (a : Z) : Z :=
  match m (Z_to_bv 64 a) with Some x => bv_unsigned x | None => 0 end.
Lemma cells_mbyte : forall (m : word -> option byte) (P n : Z), 0 <= P -> 0 <= n -> P + n <= 2 ^ 64 ->
  (forall x : word, P <= bv_unsigned x < P + n -> m x <> None) ->
  cells DPImg.psegs m P 1 1 n (fun i => wrap8 (mbyte m (P + i))).
Proof.
  intros m P n HP Hn Hb Hmp i Hi. unfold cell.
  apply rdn_pointwise; [apply length_Z_to_le_bytes | rewrite u_zw_small by lia; lia |].
  intros j Hj. assert (Ej : j = 0%nat) by lia. subst j. rewrite u_zw_small by lia. change (Z.of_nat 0) with 0.
  replace (P + 1 * i + 0) with (P + i) by lia. unfold mbyte.
  destruct (m (Z_to_bv 64 (P + i))) as [x|] eqn:E.
  - f_equal. pose proof (bv_unsigned_in_range _ x) as Rx. unfold bv_modulus in Rx.
    rewrite wrap8_id by (change (2 ^ 8) with (2 ^ Z.of_N 8); exact Rx).
    cbn [Z_to_le_bytes nth]. symmetry. apply Z_to_bv_bv_unsigned.
  - exfalso. apply (Hmp (Z_to_bv 64 (P + i))); [| exact E].
    change (Z_to_bv 64 (P + i)) with (zw (P + i)). rewrite u_zw_small by lia. lia.
Qed.

(* [comment removed for export] *)
End FXG.
Ltac inl := cbn [In]; repeat (first [ left; reflexivity | right ]).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Section INB.
  (* [comment removed for export] *)
  Variables (R0 RW regs : bvmap 5 word) (mem : word -> option byte) (q : iptrs) (s : inflate_state) (zc : ZCall) (f : Z).
  Variables (sp ra inp outp zcl fa ff w sz : Z) (b : blk).   (* E9z (      ): sz = the asked window size *)
  Local Abbreviation p := (ip_p q). Local Abbreviation strm := (ip_strm q).
  Local Abbreviation input := (zc_input zc). Local Abbreviation n := (zlength (zc_input zc)). Local Abbreviation NO := (zc_avail_out zc).

  Hypothesis HT : TWF R0 RW q inp outp s zc f fa ff sz mem.
  Hypothesis RK : rkeep RW regs FL_KEEP.
  Hypothesis G2 : getr R0 2 = zw sp.
  Hypothesis G1 : getr R0 1 = zw ra.
  Hypothesis RAr : 0 <= ra < 2 ^ 64.   (*         2026-11-02 (gzio P5): the exit is ra & -2, for any ra *)
  Hypothesis G11 : getr R0 11 = zw f.
  Hypothesis P10 : getr regs 10 = zw w.
  Hypothesis P2 : getr regs 2 = zw (sp - FL_ZWD).
  Hypothesis HZC : zcl + FL_FRA <= sp.
  Hypothesis SP47 : sp <= 2 ^ 47.
  Hypothesis IC : rod6p_clear mem.   (* DU lift (      ): was img_clear (to sec_got_hi, past seg2_lo); only rod6p_clear is used *)
  Hypothesis FA : 0 < fa < 2 ^ 64.
  Hypothesis FF : 0 < ff < 2 ^ 64.
  Hypothesis BW : blk_okz RSX mem FL_IMG_TOP zcl w sz.   (* E9z (      ): zalloc(sz), sz = 1 << wbits of the exit state; E9: was FL_WIN_N *)
  (* P4c item 5 (        21:40Z): the input block is [inp, inp + n) only, as in ICall6p's AP *)
  Hypothesis AP : all_apart ((w, sz) :: (sp - FL_FRA, FL_FRA) :: (strm, 112) :: (outp, NO) :: (inp, n) :: iblocks q (2 ^ is_wbits s)).
  (* E9p (      ): the post state's UR (inflate_p keeps UIc;        's model part) *)
  Hypothesis POSTC : postc_stmt.
  Hypothesis MEMCPY6 : memcpy_run6p.   (* P2-B:        's P memcpy kit, named for the top *)

  (* [comment removed for export] *)
  Definition cvB : icv := cvW R0 sp q inp outp zc f w sz fa ff.

  Theorem inflate_fl_inb :
    exists (regs' : bvmap 5 word) (mem' : word -> option byte) (nout : Z) (g : Z -> Z),
      let s' := fst (fst (inflate_p ivar_ref (Some (b, g)) s zc f)) in let r := snd (fst (inflate_p ivar_ref (Some (b, g)) s zc f)) in
      (forall o, 0 <= o < sz -> g o = mbyte mem (w + o))
      /\ msteps RSX (mkst regs (Z_to_bv 64 FL_A_ZB) mem (seg_rom RSX)) (mkst regs' (Z_to_bv 64 (Z.land ra (-2))) mem' (seg_rom RSX))
      /\ 0 <= nout <= NO
      /\ frame_mod mem mem' ((Z_to_bv 64 (sp - FL_IFR), FL_IFR) :: (Z_to_bv 64 strm, 112) :: (Z_to_bv 64 outp, nout) :: wz (iblocks (IP strm p w) sz))
      /\ getr regs' 10 = Z_to_bv 64 (zr_rc r) /\ getr regs' 2 = Z_to_bv 64 sp /\ getr regs' 1 = Z_to_bv 64 ra /\ rkeep R0 regs' FL_KEEP
      /\ (   (* RR exits (      ): no longer guarded by ~ RR (zr_rc r) *)
          nout = zlength (zr_output r) /\ - IPAD <= zr_consumed r <= n
          /\ FL_IREP mem' (IP strm p w) s'
          /\ izs_cells FL_MSGA mem' strm (inp + zr_consumed r) (n - zr_consumed r) (outp + nout) (NO - nout) (zr_strm r) p fa ff
          /\ holds RSX mem' outp (zr_output r)
          /\ cell DPImg.psegs mem' (strm + 88) 4 (zs_data_type (zr_strm r))).   (*        (data_type, 10-30) *)
  Proof.
    pose proof ICall6p.consts as (KA & KF & KFRA & KTOP & KRO & KIS & KWN & KIFR & KZWD).
    (* [comment removed for export] *)
    destruct HT as (sp0 & sx & cx & rx & pd & T). cbv zeta in T.   (*        PAD_OBLIV: TWF's pad pd *)
    destruct T as (Gsp & Hchk & EQL & LN & EWB & HX & Ewb & Esz & W8x & SR & RIv & CIv & Hws0 & U & ZC & HXS & MSG & HW0 & Hblk & Hwl & C & RG & WR & W3 & W4 & HMC & HUW & Mf & Mz & Ms & Mp).
    (* E9z (      ): the exit state's window bits: 8 (ASKWB, in TWF) .. 23 (LX) *)
    assert (Hwbx : 8 <= is_wbits sx <= 23).
    { pose proof HX as HX9. unfold LX in HX9. cbn [w_s w_c w_r] in HX9. destruct HX9 as (_ & (HwX & _) & _). destruct HwX; lia. }
    assert (Hpw : 2 ^ 8 <= sz <= 2 ^ 23) by (rewrite Esz; split; apply Z.pow_le_mono_r; lia).
    pose proof (ic_sp _ C) as Csp. pose proof (ic_S _ C) as CS. pose proof (ic_ZP _ C) as CZP. pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
    cbn [cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Csp, CS, CZP, CI0, CP0.
    unfold IMG6P_TOP, INF_FRAME, INF_SCRATCH in Csp.
    (* [comment removed for export] *)
    pose proof BW as BW'. unfold blk_okz, FL_WIN_N, FL_IMG_TOP in BW'. destruct BW' as (W16 & W1 & WZ & WIM & SOW).
    rewrite KFRA in HZC.
    (* [comment removed for export] *)
    assert (Esp : sp0 = sp).
    { pose proof (f_equal bv_unsigned (eq_trans (eq_sym Gsp) G2)) as E. rewrite !u_zw_small in E by (clear - Csp HZC SP47 W1 WZ Hpw; lia). exact E. }
    subst sp0.
    (* [comment removed for export] *)
    pose proof AP as A. unfold iblocks, FL_FRA, FL_ISTATE_N, FL_WIN_N in A. rewrite HW0 in A. cbn [Z.eqb app all_apart apart_from_all] in A.
    destruct A as ((AWF & AWZ & AWO & AWI & AWP & _) & _). unfold ExSmallIface.apart in AWF, AWZ, AWO, AWI, AWP.
    pose proof (mapped_of_store_ok6p mem w sz ltac:(clear - W1; lia) ltac:(clear - Hpw; lia) ltac:(clear - WZ HZC SP47 Hpw; lia) WIM SOW) as MWB0.
    change (forall x : word, w <= bv_unsigned x < w + sz -> mem x <> None) with (mapped mem w sz) in MWB0.
    assert (Hrod : rod6p_clear mem).
    { exact IC. }
    (* the grant's contents, whatever they are: the window's oracle g reads them *)
    set (g := fun o : Z => mbyte mem (w + o)).
    pose proof (cells_mbyte mem w sz ltac:(clear - W1; lia) ltac:(clear - Hpw; lia) ltac:(clear - WZ HZC SP47 Hpw; lia) MWB0) as ZWC.
    (* [comment removed for export] *)
    assert (C' : ictx cvB).
    { destruct C. cbn [cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in *.
      constructor; cbn [cvB cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq]; try assumption.
      all: unfold offimg, sep, IMG6P_TOP, INF_FRAME, INF_SCRATCH; try exact WIM.
      all: try (clear - W1 WZ HZC SP47 W16 Hpw; lia).
      all: try (clear - AWF; lia). all: try (clear - AWZ; lia). all: try (clear - AWP; lia).
      all: try (intros _; clear - AWI; lia). all: try (intros _; clear - AWO; lia).
      all: match goal with |- ?G => idtac "ICTXB-LEFT" G end. }
    (* [comment removed for export] *)
    destruct WR as (Q13 & Q10 & Q11 & Q12 & Q2 & Q8 & Q9 & Q18 & Q19 & Q20 & Q24 & Q25).
    cbn [cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Q13, Q10, Q11, Q12, Q2, Q8, Q9, Q18, Q19, Q20, Q24, Q25.
    unfold INF_FRAME in Q2.
    assert (EQW : forall r : reg, In r FL_KEEP -> getr regs r = getr RW r) by (intros r Hr; exact (RK r Hr)).
    pose proof RIv as RIx. unfold RINV in RIx. cbn [rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in RIx. destruct RIx as (Rnx & Rhv0 & Rnh & Rpt0 & Rlf0 & Rpl & Rin & Rout & Routp & Rbits & Rhold).
    pose proof HX as HXx. unfold LX in HXx. cbn [w_s w_c w_r cvW cv_NI rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in HXx. destruct HXx as (Xwrap & Xwbits & Xlive & Xflags & Xin & Xret & Xmsg & Xhd).
    pose proof (srng_win sx SR) as (Wsz2 & Wwh & Wwn & Wle & Weq).
    (* [comment removed for export] *)
    destruct (zb_store regs mem p w P10 ltac:(rewrite (EQW 19%bv ltac:(inl)); exact Q19) ltac:(clear - W1 WZ HZC SP47 Hpw; lia) ltac:(clear - CS; lia) ltac:(clear - CS; lia) Ms)
      as (R1 & Hms0 & Hfr0).
    set (M1 := wbytes mem (zw (p + 88)) (Z_to_le_bytes 8 w)) in *.   (* s1 (zlib 1.4): state->window is at 88 *)
    assert (EQ1 : forall x : word, ~ (p + 88 <= bv_unsigned x < p + 96) -> M1 x = mem x).
    { intros x Hx. subst M1. apply wbytes_inside; [clear - CS; lia | cbn; clear - CS; lia | cbn; clear - Hx; lia]. }
    set (sF := uw_fresh (sL (sR sx rx) (cR cx rx) rx) b g).
    pose proof (uw_fresh_fields (sL (sR sx rx) (cR cx rx) rx) b g) as F. cbv zeta in F. fold sF in F.
    destruct F as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19 & F20).
    pose proof (sL_fields (sR sx rx) (cR cx rx) rx) as (Gb & Gl & Gm & Gw & Gwb & Gf & Ghd & Gwin & Gblk & Gws).
    pose proof (sR_fields sx rx) as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14 & Y15).
    pose proof (cR_fields cx rx) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
    pose proof (cL_fields cvB (sR sx rx) (cR cx rx) rx) as (J1 & J2 & J3 & J4 & J5 & J6 & J7).
    assert (Hwbs : is_wbits (sL (sR sx rx) (cR cx rx) rx) = is_wbits sx) by (rewrite Gwb, Y6; reflexivity).
    (* [comment removed for export] *)
    unfold LMEMC in HMC. cbn [cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq cv_hd w_s w_c w_r] in HMC.
    change (ir_put (rpad rx)) with (ir_put rx) in HMC.
    rewrite iset_head_id0 in HMC by (rewrite sL_head; exact (sr_head6p sx SR)).
    destruct HMC as (Lsc & Llens & Lwork & Lcodes & _ & Lin & Lout & Lzs & Lfr & Loutc). unfold INF_FRAME in Lfr, Loutc.
    unfold INF_FRAME, INF_SCRATCH in Mf.
    assert (HM1 : LMEM cvB (mkW sF (cL cvB (sR sx (rpad rx)) (cR (InflatePadObliv.cpad pd (cpad cx)) (rpad rx)) (rpad rx)) (rpad rx)) M1).
    { apply LMEM_ofC; cbn [cvB cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq].
      - unfold LMEMC. cbn [cvB cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq cv_hd w_s w_c w_r].
        change (ir_put (rpad rx)) with (ir_put rx).
        split.
        { subst sF. rewrite iset_head_uw_fresh, (iset_head_id0 (sL (sR sx rx) (cR cx rx) rx)) by (rewrite sL_head; exact (sr_head6p sx SR)).
          unfold is6_scalars. rewrite is6p_vals_uw_fresh. subst M1.
          exact (is6_upd_window mem p (ISP strm 0) _ w Lsc ltac:(clear - CS; lia) ltac:(unfold is6_SIZE; clear - CS; lia)). }
        split; [rewrite F14; subst M1; apply (cells_write_other _ _ _ _ _ _ _ _ _ Llens); cbn; clear - CS; lia|].
        split; [rewrite F15; subst M1; apply (cells_write_other _ _ _ _ _ _ _ _ _ Lwork); cbn; clear - CS; lia|].
        split; [rewrite F16; subst M1; apply (cells_write_other _ _ _ _ _ _ _ _ _ Lcodes); cbn; clear - CS; lia|].
        split.
        { intros _ i Hi. rewrite F17, Hwbs, (shl32_1_pow (is_wbits sx)) by lia.
          unfold iarr_u8_of. rewrite arr_get_init. unfold init_u8, g. replace (0 + i) with i by (clear; lia). subst M1.
          apply (cells_write_other _ _ _ _ _ _ _ _ _ ZWC); [cbn; clear; lia | clear - W1 WZ HZC SP47 Hpw; lia | clear - W1 WZ HZC SP47 Hpw; lia | clear - CS; lia | cbn; clear - CS; lia | | exact Hi].
          cbn. clear - AWP. lia. }
        split.
        { subst M1. pose proof (ic_d_SI _ C) as D. cbn [cvW cv_S cv_I0 cv_NI] in D. unfold sep in D.
          intros i Hi. apply cell_write_other; [exact (Lin i Hi) | cbn; clear - CS CI0 D Hi; lia ..]. }   (* P4c: cells4, cell by cell *)
        split.
        { subst M1. destruct (Z.eq_dec (ir_put rx) 0) as [E0|E0]; [rewrite E0; intros i Hi; exfalso; clear - Hi; lia|].
          apply (cells_write_other _ _ _ _ _ _ _ _ _ Lout); cbn; pose proof (ic_d_SP _ C) as D; cbn [cvW cv_S cv_P0 cv_NO] in D; unfold sep in D; clear - CS CP0 D Rpt0 Rpl Rlf0 E0; lia. }
        split; [subst M1; pose proof (ic_d_ZS _ C) as D; cbn [cvW cv_ZP cv_S] in D; unfold sep in D;
                apply (izs6p_other _ C' mem _ (p + 88) (Z_to_le_bytes 8 w)); [exact Lzs | clear - CS; lia | cbn; clear - CS; lia | cbn; clear - D; lia]|].
        split.
        { apply (iframe6p_local _ mem M1); cbn [cvB cvW cv_sp cv_R0]; [exact Lfr | clear - Csp; lia | clear - Csp; lia |].
          intros z Hz. apply EQ1. change (Z_to_bv 64 z) with (zw z). rewrite u_zw_small by (clear - Hz Csp; lia).
          pose proof (ic_d_fS _ C) as D. cbn [cvW cv_sp cv_S] in D. unfold sep, INF_FRAME, INF_SCRATCH in D. clear - Hz D. lia. }
        subst M1. unfold INF_FRAME. pose proof (ic_d_fS _ C) as D. cbn [cvW cv_sp cv_S] in D. unfold sep, INF_FRAME, INF_SCRATCH in D.
        apply cell_write_other; [eassumption | clear - Csp; lia | cbn; clear - Csp; lia | clear - CS; lia | cbn; clear - CS; lia | cbn; clear - D; lia].
      - subst M1. pose proof (ic_o_S _ C) as D. cbn [cvW cv_S] in D. unfold offimg, IMG6P_TOP in D.
        apply rod6p_store; [exact Hrod | clear - CS; lia | cbn; clear - CS; lia | cbn; unfold ROD6P_LO, ROD6P_HI; clear - D; lia].
      - unfold INF_FRAME, INF_SCRATCH. intros x Hx. subst M1. apply wbytes_grows. exact (Mf x Hx).
      - intros x Hx. subst M1. apply wbytes_grows. exact (Mz x Hx).
      - intros x Hx. subst M1. apply wbytes_grows. exact (Ms x Hx).
      - intros x Hx. subst M1. apply wbytes_grows. exact (Mp x Hx).
      - intros _ x Hx. subst M1. apply wbytes_grows. exact (MWB0 x Hx). }
    (* [comment removed for export] *)
    (* s1 (zlib 1.4): updatewindow's frame holds inflate()'s s0 .. s4 = S, ret, have, left, out - left *)
    assert (HF1 : UWF cvB M1 p (ir_ret rx mod 2 ^ 64) (ir_have rx) (ir_left rx) (ir_out rx - ir_left rx)).
    { unfold UWF. cbn [cvB cvW cv_sp]. unfold UWC, INF_FRAME in HUW. unfold INF_FRAME. destruct HUW as (U1 & U2 & U3 & U4 & U5 & U6).
      pose proof (ic_d_fS _ C) as D. cbn [cvW cv_sp cv_S] in D. unfold sep, INF_FRAME, INF_SCRATCH in D.
      subst M1. repeat match goal with |- _ /\ _ => split end;
        (apply cell_write_other; [eassumption | clear - Csp; lia | cbn; clear - Csp; lia | clear - CS; lia | cbn; clear - CS; lia | cbn; clear - D; lia]). }
    (* [comment removed for export] *)
    pose proof (inflate_p_granted cvB s zc sx cx rx b g Hchk EQL LN EWB ltac:(exact Hwbx) Hws0
                  ltac:(clear - Wwn; lia) ltac:(clear - Wwh; lia) ltac:(cbn [cvB cvW cv_NI]; clear - Xin; lia)
                  ltac:(clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia)) as [EQP ASK].
    fold sF in EQP. cbn [cvB cvW cv_flush] in EQP, ASK.
    (* E9 (      ): LX of the loop state under cvB (its window is now 2^wbits bytes) *)
    assert (HXB : LX cvB (mkW sx (InflatePadObliv.cpad pd (cpad cx)) (rpad rx))).
    { pose proof HX as HX0. unfold LX in HX0 |- *. cbn [w_s w_c w_r cvB cvW cv_NI cv_WN] in HX0 |- *.
      destruct HX0 as (A1 & (A2 & _) & A3). split; [exact A1|]. split; [| exact A3].
      split; [exact A2|]. right. split; [lia | exact Esz]. }
    (* [comment removed for export] *)
    destruct (inflate_resume6p cvB C' MEMCPY6
                sx (InflatePadObliv.cpad pd (cpad cx)) (rpad rx) sF R1 M1 (outp + ir_put rx) (ir_out rx - ir_left rx)
                ltac:(cbn [cvB cvW cv_WN]; unfold uw_ws; exact Esz) SR RIv CIv HXB Hws0
                ltac:(intros fd Hfd; cbn [In] in Hfd;
                      destruct Hfd as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]]; first [assumption | apply uw_fresh_back])
                ltac:(cbn [cvB cvW cv_WN]; rewrite Esz, F17, Hwbs, <- (shl32_1_pow (is_wbits sx)) by lia; apply arr_len_fresh) HM1 eq_refl eq_refl
                ltac:(split; [| split; [cbn [cvB cvW cv_WB]; rewrite (Hfr0 10%bv); exact P10 | exact HF1]];
                      unfold uw_regs; cbn [cvB cvW cv_S cv_sp cv_P0]; unfold INF_FRAME; rewrite !Hfr0;
                      split; [rewrite (EQW 8%bv ltac:(inl)); exact Q8|]; split; [rewrite (EQW 9%bv ltac:(inl)); exact Q9|];
                      split; [rewrite (EQW 19%bv ltac:(inl)); exact Q19 | rewrite P2, KZWD; apply f_equal; clear; lia])
                ltac:(rewrite (Hfr0 21%bv), (EQW 21%bv ltac:(inl)); exact Q25)   (* s1: x21 = the input length (WSTR's last row) *)
                ltac:(rewrite (Hfr0 25%bv), (EQW 25%bv ltac:(inl)); exact Q24)   (* s1: x25 = out *)
                ltac:(rewrite (Hfr0 3%bv), (EQW 3%bv ltac:(inl)); cbn [cvB cvW cv_R0]; exact W3)
                ltac:(rewrite (Hfr0 4%bv), (EQW 4%bv ltac:(inl)); cbn [cvB cvW cv_R0]; exact W4))
      as (R5 & M5 & Hms5 & A10 & A2 & Asv & A3 & A4 & Hg5 & HE5 & CM5 & HXS5 & Hmsg5 & Hno5 & HCC5).
    cbv zeta in CM5, HXS5.
    (* E9p (      ): the walk's final icall is the model's, padded (cL_pad); its state is the model's (sL_pad) *)
    assert (Ecf : cL cvB (sR sx (rpad rx)) (cR (InflatePadObliv.cpad pd (cpad cx)) (rpad rx)) (rpad rx) = InflatePadObliv.cpad pd (cpad (cL cvB (sR sx rx) (cR cx rx) rx)))
      by (rewrite cR_padq; apply cL_padq).
    rewrite Ecf in CM5, Hno5, HCC5, Hmsg5.
    change (uwc sF (ic_outbuf (InflatePadObliv.cpad pd (cpad cx))) (ir_put (rpad rx)) (ir_out (rpad rx) - ir_left (rpad rx)))
      with (uwc sF (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx)) in CM5, HXS5.
    cbn [InflatePadObliv.cpad cpad icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in Hno5, Hmsg5.
    cbn [cvB cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Hms5, A10, A2, Asv, A3, A4, HE5, Hno5, Hmsg5.
    rewrite G1, u_zw_small in Hms5 by exact RAr.
    set (cf := cL cvB (sR sx rx) (cR cx rx) rx) in *.
    set (s5 := uwc sF (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx)) in *.
    (* [comment removed for export] *)
    exists R5, M5, (ir_put rx), g.
    cbv zeta. destruct (inflate_p ivar_ref (Some (b, g)) s zc f) as [[s' r'] asked] eqn:EP. cbn [fst snd] in EQP |- *.
    assert (WCs : WCL s).   (* E9z window (      ): postc's WCL, from LXS and the absent window *)
    { intros W0. pose proof HXS as (Lw & Lwb & _). split; [clear - Lw W0; lia|].
      split; [clear - Lwb W0; lia | exact Hblk]. }
    pose proof (POSTC ivar_ref (Some (b, g)) s zc f U ZC ltac:(clear - CI0; lia) WCs) as U'. rewrite EP in U'. cbn [fst snd] in U'.
    injection EQP as Es' Er'. subst s' r'. fold cf.
    assert (Hput : 0 <= ir_put rx <= NO) by (clear - Rpt0 Rlf0 Rpl; lia).
    split; [intros o _; reflexivity|].
    split; [eapply msteps_trans; [exact Hms0 | exact Hms5]|].
    split; [exact Hput|].
    split.
    { (* [comment removed for export] *)
      split.
      - intros a Hout. pose proof (u64_range a) as Ha.
        unfold iblocks, FL_IFR, FL_ISTATE_N, FL_WIN_N in Hout. cbn [ip_p ip_w ip_strm] in Hout.
        replace (w =? 0) with false in Hout by (symmetry; apply Z.eqb_neq; clear - W1; lia).
        cbn [outside wz map fst snd app] in Hout. unfold in_rng in Hout. change (Z_to_bv 64) with zw in Hout.
        destruct Hout as (H1 & H2 & H3 & H4 & H5 & _).
        rewrite u_zw_small in H1 by (clear - Csp; lia). rewrite u_zw_small in H4 by (clear - CS; lia). rewrite u_zw_small in H5 by (clear - W1 WZ HZC SP47 Hpw; lia).
        rewrite (HE5 a); [| unfold INF_FRAME, INF_SCRATCH; clear - H1; lia | clear - H4; lia | clear - H5; lia].
        apply EQ1. clear - H4. lia.
      - intros x Hx. apply Hg5. subst M1. apply wbytes_grows. exact Hx. }
    cbn [zret_of_icall zr_rc zr_consumed zr_output zr_strm].
    split; [exact A10|]. split; [exact A2|].
    split; [rewrite (Asv 1%bv (in_eq _ _)); exact G1|].
    split.
    { intros rg Hrg. unfold FL_KEEP in Hrg. cbn [In] in Hrg.
      destruct Hrg as [<-|[<-|Hrg]]; [exact A3 | exact A4 |]. apply Asv. cbn [In]. clear - Hrg. tauto. }
    unfold CCUR in HCC5. cbn [cvB cvW cv_NI cv_NO InflatePadObliv.cpad cpad icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in HCC5. destruct HCC5 as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
    rewrite Hno5.
    split; [rewrite arr_slice_length; clear - Hput; lia|].
    split; [rewrite <- Hno5 in *; clear - V1 V2 V3; lia|].
    (* [comment removed for export] *)
    pose proof (uwc_fields sF (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx)) as UF. cbv zeta in UF. fold s5 in UF.
    destruct UF as (_ & _ & _ & _ & _ & U6 & _ & _ & _ & _ & U11).
    assert (Hblk5 : is_window_blk s5 = Some b) by (rewrite U11; exact F18).
    assert (Hwl5 : arr_len (is_window s5) = sz).
    { destruct U' as ((SR' & _ & WS') & _). rewrite Hblk5 in WS'. destruct WS' as [L' _]. rewrite L', U6, F8, Hwbs. exact (eq_sym Esz). }
    destruct CM5 as [Rod5 Sc5 Lens5 Work5 Codes5 Win5 In5 Out5 Zs5 _ _ _ _ _].
    cbn [cvB cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq cv_hd] in *.
    split.
    { (* [comment removed for export] *)
      unfold FL_IREP, ISREP6p, IRANGES. cbn [ip_p ip_strm ip_w]. unfold FL_ISTATE_N, FL_WIN_N.
      split; [| split].
      - split; [rewrite <- (iset_head_id0 s5 (sr_head6p s5 (proj1 (proj1 U')))); exact Sc5|]. split; [exact Lens5|]. split; [exact Work5|]. split; [exact Codes5|].
        split; [intros _; rewrite Hwl5; apply Win5; clear - Hpw; lia|].
        split; [rewrite Hblk5; split; [intros E; exfalso; clear - E W1; lia | intros E; discriminate E]|].
        intros _; rewrite U6, F8, Hwbs, Hwl5; exact Esz.
      - destruct U' as ((SR' & _) & _). destruct SR' as (Smode' & _). exact Smode'.
      - unfold IRANGES, FL_ISTATE_N, FL_WIN_N in RG. clear - RG W1 WZ HZC SP47 Hpw. lia. }
    split.
    { (* [comment removed for export] *)
      unfold izs6p in Zs5. cbn [cvB cvW cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq InflatePadObliv.cpad cpad icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in Zs5.
      destruct Zs5 as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      replace (inp - IPAD + (ic_next_in cf + IPAD)) with (inp + ic_next_in cf) in Z0 by (clear; lia).
      unfold izs_cells, cell8, cell4, FL_MSGA. cbn [zstrm_of_icall zs_total_in zs_total_out zs_adler zs_msg]. unfold cell in *.
      rewrite Z.add_0_r in Z0. rewrite Hno5 in Z24.
      replace (n - ic_next_in cf) with (ic_avail_in cf) by (clear - V3; lia).
      replace (NO - ir_put rx) with (ic_avail_out cf) by (rewrite <- Hno5; clear - V6; lia).
      repeat match goal with |- _ /\ _ => split end; assumption. }
    split; [| unfold izs6p in Zs5; cbn [cvB cvW cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq InflatePadObliv.cpad cpad icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in Zs5;
              destruct Zs5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Zdt); exact Zdt].   (*        (data_type, 10-30) *)
    (* [comment removed for export] *)
    pose proof (arr_slice_length (ic_outbuf cf) 0 (ir_put rx)) as Hl.
    apply cells_holds; [clear - CP0; lia | rewrite Hl; clear - CP0 Hput; lia |].
    rewrite Hl. replace (Z.max 0 (ir_put rx)) with (ir_put rx) by (clear - Hput; lia).
    rewrite <- Hno5. eapply cells_extf; [exact Out5|]. intros i Hi. cbn beta. symmetry. apply nth_arr_slice0. exact Hi.
  Qed.
End INB.
End FXG.
