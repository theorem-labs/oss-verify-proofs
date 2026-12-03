(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                 the tables after CODELENS, first
   part: from the loop's end cl_E through the lens[256] check (0 is "missing end-of-block", tl_eob) and the call of
   inflate_table(LENS) (tl_call, through itcall_ib), to its return tab_LR with the relation lrel; refused is "invalid
   literal/lengths set" (tl_bad). The stores of the call site and the call keep TABLE's frame and state cells.
   zlib 1.4 (                       ): cl_E (+0xc10) loads s3 = left, a2 = put, s10 = in() from frames 392 / 296 / 400
   and stores s8 = &codes to next and lencode, so tl_call takes x24 = S + 1384 (the loop reloads s8 from frame 80
   before every check); lrel holds IBVARS3 (a2 is the call's argument), s4 = nlen's shadow address, s3 = left, s10 =
   in(), and put's frame cell (tkeepL). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a IbA_TabFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage InflateFast InflateArms InfBack InflateGarbBase InflateInv InflateInvTab InflateInvDec InfBackClinv InfBackTabs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbA_Sto6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbPull6a IbIn6a IbA_Tab0a IbA_TabMa IbA_Tab1a IbA_Tab3a IbA_Tab6a IbA_Tab7a IbA_Tab8a IbA_Tab9a IbA_Tab11a IbA_Tab12a IbA_TabFa IbA_TabIa IbA_FrSa IbA_Tab13a IbA_Tab16a IbA_Cl2a IbA_ClMa IbA_ClM3a IbA_Cl9a IbA_Cl12a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

(* a frame / state block cell's separations *)
Local Ltac ckz := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section ClTabL.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> ib_mframe v M M' -> HP M'.
  Context {SCR : franges}.
  Hypothesis ITC : itcall_ib v HP RNG SCR.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).
  Local Abbreviation CP := (bc_CP v).
  Local Abbreviation ZP := (bc_ZP v).

  (** tkeep but s3, which holds left from cl_E on (zlib 1.4: `ld s3,392(s1)` at +0xc20; left stays in frame 392 too) *)
  Definition tkeepL (w : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let r := w_r w in
    cell s6a_segs M (FA + 392) 8 (ir_left r) /\ tfr v M /\ 0 <= ir_left r < 2 ^ 63
    /\ cell s6a_segs M (FA + 296) 8 (bc_W v + ir_put r)
    /\ 0 <= ir_bits r < 64 /\ 0 <= ir_hold r < 2 ^ ir_bits r
    /\ (forall j, 0 <= j < ir_have r -> 0 <= arr_get (ic_input (w_c w)) (ir_next r + j) < 256).

  (** at inflate_table(LENS)'s return (tab_LR). zlib 1.4: IBVARS3 (a2 is the call's argument; put stays in frame 296),
      s4 = nlen's shadow address, s3 = left, s10 = in() (1.3.1: s8 = S + 148, s10 = CP) *)
  Definition lrel (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let w := b_w bx in let s := w_s w in let r := lt_itr w in
    IBMEM v (bset_w bx (wset_s w (iset_work (iset_codes s (Callee6i.it_tbl r)) (Callee6i.it_work r)))) I0 M
    /\ HP M /\ IBFIX v R /\ IBVARS3 w R /\ tkeepL w R M /\ tfr2 v M /\ tcells v s M
    /\ getr R 10 = zw (Callee6i.it_ret r) /\ getr R 20 = zw ((S + 148) / 2 ^ 3 + 2147450880)
    /\ getr R 19 = zw (ir_left (w_r w))
    /\ getr R 26 = zw AddrA.f_ib_in
    /\ (Callee6i.it_ret r = 0 \/ Callee6i.it_ret r = 1 \/ Callee6i.it_ret r = -1)
    /\ cell s6a_segs M (S + 160) 8 (S + 1384 + 4 * Callee6i.it_table r)
    /\ cell s6a_segs M (S + 136) 4 (Callee6i.it_bits r) /\ cell s6a_segs M (S + 120) 8 (S + 1384)
    /\ (Callee6i.it_ret r = 0 -> 1 <= Callee6i.it_bits r <= 15 /\ 2 <= Callee6i.it_table r <= 852).

  (** lens[256] <> 0: the call site and inflate_table(LENS) *)
  Lemma tl_call : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    cle v HP bx I0 R M -> getr R 24 = zw (S + 1384) ->
    is_nlen (w_s (b_w bx)) + is_ndist (w_s (b_w bx)) <= is_have (w_s (b_w bx)) ->
    arr_get (is_lens (w_s (b_w bx))) 256 <> 0 ->
    exists R2 M2, mstepsF s6a_segs RNG (mkst R (zw cl_E) M s6a_rom) (mkst R2 (zw tab_LR) M2 s6a_rom)
      /\ ib_mframeS v SCR M M2 /\ lrel bx I0 R2 M2.
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M HE G24 Hge He1.
    destruct HE as (HM & HPM & HF & HV & TK & T2 & TC & G20 & G26 & C104 & C120 & C144 & Hnx & HI & Hm & Hn & Hz).
    clA_ctx v C HM.
    pose proof (bm_arrs _ _ _ _ HM) as (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & _).
    pose proof (bm_mode _ _ _ _ HM) as Cmd.
    assert (C16 : cell s6a_segs M (FA + 8) 8 (S + 680)) by tb_fs.
    assert (C384 : cell s6a_segs M (FA + 80) 8 (S + 1384)) by tb_fs.
    assert (C120f : cell s6a_segs M (FA + 128) 8 (S + 160)) by tb_fs.
    assert (C424 : cell s6a_segs M (FA + 424) 8 (S + 120)) by tb_fs.
    assert (C408 : cell s6a_segs M (FA + 408) 8 (S + 136)) by tb_fs.
    assert (C440 : cell s6a_segs M (FA + 440) 8 (S + 168)) by tb_fs.
    assert (C48 : cell s6a_segs M (FA + 56) 8 (S + 808)) by tb_fs.
    assert (C232 : cell s6a_segs M (FA + 232) 8 (S + 148)) by tb_fs.
    assert (C401 : cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in) by tb_fs.
    assert (W392 : forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None)
      by (intros y Hy; apply (bm_map_f _ _ _ _ HM); lia).
    assert (C184 : cell s6a_segs M (FA + 192) 8 (shadow_of (ZP + 48))) by tb_fs.
    assert (C192 : cell s6a_segs M (FA + 200) 8 (ZP + 48)) by tb_fs.
    assert (C368 : cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8))) by tb_fs.
    assert (C376 : cell s6a_segs M (FA + 368) 8 (S + 8)) by tb_fs.
    assert (Cbad : cell s6a_segs M (FA + 272) 8 BAD) by tb_fs.
    assert (ShZ : cell s6a_segs M (shadow_of (ZP + 48)) 1 0)
      by (apply (shz0_cell s6a_segs M ZP 112); [lia | lia | lia | exact ZZ | lia]).
    assert (Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0)
      by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    assert (WZ : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None)
      by (intros y Hy; apply (bm_map_Z _ _ _ _ HM); lia).
    assert (W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    assert (WT : forall x : word, S + 120 <= bv_unsigned x < S + 168 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F22). pose proof HV as (V26 & V18 & V21).
    pose proof TK as (T22 & CL & (T32 & T88 & T240) & Hlf & CPt & Hb & Hh & Hin).
    pose proof T2 as (U8 & U344 & U336).
    pose proof TC as (A128 & A132 & A136 & A140).
    pose proof HI as (Hnl & Hnd & Hhv & _ & _ & Hlb & L15 & _).
    assert (HFA : 0 < FA < 2 ^ 59) by lia. assert (HS : 0 < S < 2 ^ 47) by lia.
    assert (HZ : 0 < ZP < 2 ^ 47) by lia. assert (HFN : 472 <= bc_sp v - FA) by lia.
    set (w := b_w bx) in *. set (s := w_s w) in *.
    rewrite Hm in Cmd.
    pose proof (Cl 256 ltac:(lia)) as C664. cbv beta in C664. replace (S + 168 + 2 * 256) with (S + 680) in C664 by lia.
    pose proof (B1 256 ltac:(lia)) as He.
    pose proof (tab_e_lens M R FA S ZP (bc_sp v - FA) (ir_left (w_r w)) (bc_W v + ir_put (w_r w))) as W. clA_feed W.
    assert (HTab : 0 <= TABLE < 2 ^ 31) by (unfold TABLE; lia). assert (HTab2 : TABLE <> 16209) by (unfold TABLE; lia).
    specialize (W TABLE (arr_get (is_lens s) 256) (is_nlen s)). clA_feed W.
    destruct W as (R1 & MS1 & R1_19 & R1_10 & R1_11 & R1_12 & R1_13 & R1_14 & R1_15 & R1_1 & R1_26 & FR1).
    (* lia below sees only the separations it needs (each disjunction in sight doubles its work) *)
    clear DZS DZF DSN DSC DfN.
    assert (Hm' : is_mode s <> LEN) by (rewrite Hm; unfold TABLE, LEN; lia).
    pose proof (ibmem_stab_a v C bx I0 M (S + 160) (Z_to_le_bytes 8 (S + 1384)) HM Hm' ltac:(lia) ltac:(tb_len)) as H1.
    pose proof (ibmem_stab_a v C bx I0 _ (S + 120) (Z_to_le_bytes 8 (S + 1384)) H1 Hm' ltac:(lia) ltac:(tb_len)) as H2.
    pose proof (ibmem_stab_a v C bx I0 _ (S + 136) (Z_to_le_bytes 4 9) H2 Hm' ltac:(lia) ltac:(tb_len)) as HM1.
    set (M1 := wbytes (wbytes (wbytes M (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384))) (zw (S + 120))
                              (Z_to_le_bytes 8 (S + 1384))) (zw (S + 136)) (Z_to_le_bytes 4 9)) in *.
    assert (MF1 : ib_mframe v M M1)
      by (subst M1; apply (ib_mframe_trans v _ (wbytes (wbytes M (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384))) (zw (S + 120))
                              (Z_to_le_bytes 8 (S + 1384))) _);
          [apply (ib_mframe_trans v _ (wbytes M (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384))) _) | ]; clA_mfr 3).
    assert (CK1 : forall a k x, 0 <= a -> a + Z.of_nat k <= 2 ^ 64 ->
                    (a + Z.of_nat k <= S + 120 \/ S + 128 <= a) -> (a + Z.of_nat k <= S + 136 \/ S + 140 <= a) ->
                    (a + Z.of_nat k <= S + 160 \/ S + 168 <= a) ->
                    cell s6a_segs M a k x -> cell s6a_segs M1 a k x).
    { intros a k x Ha0 Ha1 D3 D4 D5 Cx. subst M1.
      repeat (apply cell_write_other; [| rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                                          clear - Ha0 Ha1 D3 D4 D5 HS S47; lia ..]).
      exact Cx. }
    assert (C144' : cell s6a_segs M1 (S + 160) 8 (S + 1384 + 4 * 0)).
    { rewrite Z.mul_0_r, Z.add_0_r. subst M1. repeat (apply cell_write_other; [| tb_len ..]).
      apply cell_write_same; lia. }
    assert (C104' : cell s6a_segs M1 (S + 120) 8 (S + 1384)).
    { subst M1. repeat (apply cell_write_other; [| tb_len ..]). apply cell_write_same; lia. }
    assert (C120' : cell s6a_segs M1 (S + 136) 4 9) by (subst M1; apply cell_write_same; lia).
    assert (RET : ret_ok (zw tab_LR)) by (unfold tab_LR, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
    destruct (ITC bx I0 M1 R1 LENS 0 (is_nlen s) 0 9 (S + 136) (zw tab_LR) HM1 (HP_mf M M1 HPM MF1)
                ltac:(unfold IBFIX; clA_keepr; exact HF) Hm R1_10
                ltac:(rewrite R1_11; f_equal; lia) R1_12 R1_13 R1_14 R1_15 R1_1 RET ltac:(left; reflexivity)
                C144' C120' ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(intros s0 Hs0; fold w s; pose proof (L15 (0 + s0) ltac:(lia)); lia)
                ltac:(intros E; discriminate E) ltac:(intros E; discriminate E) ltac:(lia) ltac:(lia)
                ltac:(cbn [InftreesCoverage.it_room]; unfold ENOUGH_LENS; lia))
      as (R2 & M2 & MS2 & R2_10 & Hrt & FR2 & HM2 & HP2 & C144'' & C120'' & Hok & MF2 & KP2).
    cbv zeta in Hok, HM2, R2_10, Hrt, C144'', C120''.
    fold w in Hok, HM2, R2_10, Hrt, C144'', C120''. fold s in Hok, HM2, R2_10, Hrt, C144'', C120''.
    change (inflate_table LENS (is_lens s) 0 (is_nlen s) (is_codes s) 0 9 (is_work s)) with (lt_itr w)
      in Hok, HM2, R2_10, Hrt, C144'', C120''.
    assert (CK2 : forall a k x, (FA <= a /\ a + Z.of_nat k <= bc_sp v \/ S <= a /\ a + Z.of_nat k <= S + 7176) ->
                    (a + Z.of_nat k <= S + 808 \/ S + 7176 <= a) -> (a + Z.of_nat k <= S + 160 \/ S + 168 <= a) ->
                    (a + Z.of_nat k <= S + 136 \/ S + 140 <= a) ->
                    cell s6a_segs M1 a k x -> cell s6a_segs M2 a k x).
    { intros a k x Ha D1 D2 D3 Cx. apply (cell_eq_on M1 M2); [clear - Ha HS S47 Fa1 Fa2 Csp1 Csp2 Csp4; lia | clear - Ha HS S47 Fa1 Fa2 Csp1 Csp2 Csp4; lia | | exact Cx].
      intros y Hy. apply KP2; [clear - Ha Hy; lia | cbn [in_franges]; clear - D1 D2 D3 Hy; lia]. }
    assert (Kq : forall q : reg, reg_in q it_clob_ib = false -> reg_in q [1; 10; 11; 12; 13; 14; 15; 19; 26]%bv = false ->
                 getr R2 q = getr R q).
    { intros q Q1 Q2. rewrite (FR2 q Q1). exact (FR1 q Q2). }
    (* a cell of the frame or the state block, away from the call site's and the call's stores *)
    assert (CK : forall a k x, (FA <= a /\ a + Z.of_nat k <= bc_sp v \/ S <= a /\ a + Z.of_nat k <= S + 7176) ->
                   (a + Z.of_nat k <= S + 120 \/ S + 128 <= a) -> (a + Z.of_nat k <= S + 136 \/ S + 140 <= a) ->
                   (a + Z.of_nat k <= S + 160 \/ S + 168 <= a) -> (a + Z.of_nat k <= S + 808 \/ S + 7176 <= a) ->
                   cell s6a_segs M a k x -> cell s6a_segs M2 a k x).
    { intros a k x Ha D3 D4 D5 D6 Cx. apply CK2; [exact Ha | exact D6 | exact D5 | exact D4 |].
      apply CK1; [clear - Ha HS S47 Fa1 Fa2 Csp1 Csp2 Csp4; lia | clear - Ha HS S47 Fa1 Fa2 Csp1 Csp2 Csp4; lia
                 | exact D3 | exact D4 | exact D5 | exact Cx]. }
    exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    split; [exact (ib_mframeS_trans_l v SCR _ _ _ MF1 MF2)|].
    unfold lrel. fold w s.
    split; [exact HM2|]. split; [exact HP2|].
    split; [unfold IBFIX; rewrite !Kq by reflexivity; exact HF|].
    split; [unfold IBVARS3; rewrite !Kq by reflexivity; exact HV|].
    split.
    { unfold tkeepL. cbv zeta.
      split; [apply CK; [ckz .. | exact CL]|].
      split; [split; [|split]; (apply CK; [ckz .. | assumption])|].
      split; [exact Hlf|]. split; [apply CK; [ckz .. | exact CPt]|].
      split; [exact Hb|]. split; [exact Hh | exact Hin]. }
    split; [split; [|split]; (apply CK; [ckz .. | assumption])|].
    split; [split; [|split; [|split]]; (apply CK; [ckz .. | assumption])|].
    split; [exact R2_10|]. split; [rewrite Kq by reflexivity; exact G20|].
    split; [rewrite FR2 by reflexivity; exact R1_19|].
    split; [rewrite FR2 by reflexivity; exact R1_26|].
    split; [exact Hrt|]. split; [exact C144''|]. split; [exact C120''|].
    split; [apply CK2; [ckz .. | exact C104']|].
    intros Hr0. destruct (Hok Hr0) as (Hlb1 & Hnx1). cbn [InftreesCoverage.it_room] in Hnx1. unfold ENOUGH_LENS in Hnx1.
    lia.
  Qed.
End ClTabL.
End FXG.
