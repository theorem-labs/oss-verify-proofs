(* ZIB_A, arm group LEN (g-residue,           ,           (b)): LEN's fast path on the dsl ASan image, the part
   before inflate_fast's call (the twin of                  's lf_facts / lf_pre_any): what the loop invariant gives
   the fast path (lf_factsA), the stores before the call (IbA_LenFast2a.lf_pre_a / IbA_LenFast2b.lf_pre_b, either
   way whave goes), and the ASan premises of IfBkSpec6a's contract at the call (lf_ashA: the shadow base, the shadow
   facts, the layout ranges, the footprint) from IBMEM and IBFP.
   zlib 1.4 (unit-d           ): no whave update before the call (spec/zmodel/InfBack.v l.204; J6BP/IbA_LenFast1p.lf_s
   keeps whave), so lf_pre_anyA is the one leg IbA_LenFast2a.lf_pre_a. LEN's entry first spills s4 = (S + 108) >> 3
   to the frame temp FA + 240 (+ 0x14d4), which IBMEM does not read (IbA_TabFa.ibmem_ftmp): lf_pre_anyA returns that
   memory M0 with IBMEM at it, and the six stores of lf_mem1 over it (agree_out (lf_FA v) M0 M1). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6B Require Import IbFastShift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenFast1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require IfBkRunp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbRt6a IbIn6a IbStk6a IbFp6a IfBkSpec6a IbA_LenFast2a IbA_LenFast2b IbA_LenFast5a IbA_TabFa.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* A08 speed kit step 6 (            ): lia over Z arithmetic only, the full lia as fallback. is_arithD / keep_arithD =
              's is_arithZ / keep_arith (                     ) plus the \/ case. *)
Local Ltac is_arithD T :=
  lazymatch T with
  | ?A /\ ?B => is_arithD A; is_arithD B
  | ?A \/ ?B => is_arithD A; is_arithD B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arithD :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithD T then fail else clear H
         end.
Local Ltac lia_k := first [ (keep_arithD; lia) | lia ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** a sub-range's shadow in the footprint *)
Lemma rng_sh_sub : forall RNG P L a n, rng RNG (shadow_of P) (Z.of_nat (nshz P L)) -> 0 <= P -> P <= a -> 0 < n ->
  a + n <= P + L -> rng_sh RNG a n.
Proof.
  intros RNG P L a n H HP Ha Hn HL. unfold rng_sh.
  pose proof (shr3_mono P a HP Ha) as M1.
  pose proof (shr3_mono (a + n - 1) (P + L - 1) ltac:(lia) ltac:(lia)) as M2.
  pose proof (shr3_mono a (a + n - 1) ltac:(lia) ltac:(lia)) as M3.
  pose proof (shr3_mono P (P + L - 1) HP ltac:(lia)) as M4.
  assert (NE : Z.of_nat (nshz P L) = Z.shiftr (P + L - 1) 3 - Z.shiftr P 3 + 1) by (unfold nshz; lia).
  assert (NE' : Z.of_nat (nshz a n) = Z.shiftr (a + n - 1) 3 - Z.shiftr a 3 + 1) by (unfold nshz; lia).
  eapply rng_sub; [exact H | unfold shadow_of; lia | rewrite NE, NE'; unfold shadow_of; lia].
Qed.

(* zlib 1.4 (unit-d           ): lf_s keeps whave in every case. 1.3.1's lf_s_whave_bA (whave < wsize: whave =
   wsize - left) does not hold at 1.4 and is gone (no text outside J6BA / ZIBA cited it); lf_s_whave_aA keeps its
   statement *)
Lemma lf_s_whaveA : forall w, is_whave (lf_s w) = is_whave (w_s w).
Proof. intros w. reflexivity. Qed.
Lemma lf_s_whave_aA : forall w, is_wsize (w_s w) <= is_whave (w_s w) -> is_whave (lf_s w) = is_whave (w_s w).
Proof. intros w _. exact (lf_s_whaveA w). Qed.

(* a cell through stores elsewhere, or the last store's own *)
Local Ltac cw :=
  first [ assumption
        | apply cell_write_same; [lia | lia]
        | apply cell_write_other; [cw | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                  | rewrite length_Z_to_le_bytes; lia] ].
(* agree_out through stores inside F *)
Local Ltac aw :=
  first [ apply agree_out_refl
        | apply agree_out_wbytes; [aw | lia | rewrite length_Z_to_le_bytes; lia
                                  | intros ?x ?Hx; rewrite length_Z_to_le_bytes in Hx; cbn [in_franges lf_FA]; lia] ].
Local Ltac fsl Hfr :=
  apply (ib_fslot _ _); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].

Section Pre.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation S := (bc_S v). Local Abbreviation FA := (fa_of (bc_sp v)). Local Abbreviation CP := (bc_CP v).
  Local Abbreviation W := (bc_W v). Local Abbreviation WN := (bc_WN v). Local Abbreviation ZP := (bc_ZP v).
  Local Abbreviation NF := (bc_NF v). Local Abbreviation CSP := (bc_CSP v).
  Local Abbreviation INP := (bc_INP v). Local Abbreviation INN := (bc_INN v).
  Local Abbreviation NIN := (bc_NIN v). Local Abbreviation NN := (bc_NN v).

  (** what the loop invariant must give LEN's fast path (J6BP/IbA_LenFastp.lf_facts) *)
  Record lf_factsA (b : ibst) : Prop := LFFA {
    lfa_in_len : arr_len (ic_input (w_c (b_w b))) = ir_next (w_r (b_w b)) + ir_have (w_r (b_w b));
    lfa_next : 0 <= ir_next (w_r (b_w b));
    lfa_in_b : forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256;
    lfa_win_len : arr_len (is_window (w_s (b_w b))) = WN;
    lfa_win_b : forall i, 0 <= i < WN -> 0 <= arr_get (is_window (w_s (b_w b))) i < 256;
    lfa_put : 0 <= ir_put (w_r (b_w b));
    lfa_put_left : ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) = is_wsize (w_s (b_w b));
    lfa_wsize : is_wsize (w_s (b_w b)) <= WN;
    lfa_hold : 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b));
    lfa_bits : 0 <= ir_bits (w_r (b_w b)) < 64;
    lfa_whave : 0 <= is_whave (w_s (b_w b)) < 2 ^ 31;
    lfa_wnext : 0 <= is_wnext (w_s (b_w b)) < 2 ^ 31;
    lfa_lb : 0 <= is_lenbits (w_s (b_w b)) <= 15 /\ 0 <= is_distbits (w_s (b_w b)) <= 15;
    lfa_sane : 0 <= is_sane (w_s (b_w b)) < 2 ^ 31;
    lfa_lc : match is_lencode (w_s (b_w b)) with CDyn ofs => 0 <= ofs <= 1444 | _ => True end;
    lfa_dc : match is_distcode (w_s (b_w b)) with CDyn ofs => 0 <= ofs <= 1444 | _ => True end;
    lfa_msg : ic_msg (w_c (b_w b)) = MSG_NULL;
    lfa_ffok : IfBkRunp.ff_ok_bk (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)) = true }.

  (** ** LEN's stores before the call. zlib 1.4 (unit-d           ): one leg (no whave update); x20 = s4 =
      (S + 108) >> 3 at LEN's entry (IbArmL6a), spilled to the frame temp FA + 240 first: M0 is that memory, IBMEM
      holds at it, and M1 is lf_mem1's six stores over it *)
  Lemma lf_pre_anyA : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> getr R 20 = zw (Z.shiftr (S + 108) 3) -> IBVARS v (b_w b) R ->
    is_mode (w_s (b_w b)) = LEN -> cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) ->
    6 <= ir_have (w_r (b_w b)) -> 258 <= ir_left (w_r (b_w b)) -> lf_factsA b ->
    exists R1 M0 M1, mstepsF s6a_segs RNG (mkst R (zw (pcb_arm LEN)) M s6a_rom)
                       (mkst R1 (zw AddrA.f_inflate_fast) M1 s6a_rom)
      /\ getr R1 1 = zw lf_A /\ getr R1 10 = zw ZP /\ getr R1 11 = zw (is_wsize (w_s (b_w b))) /\ LFREGS ZP S R1
      /\ (forall q, reg_in q [1; 10; 11; 12; 18; 19; 20; 21; 22; 24; 26]%bv = false -> getr R1 q = getr R q)
      /\ IBMEM v b I0 M0 /\ ib_mframe v M M0
      /\ agree_out (lf_FA v) M0 M1 /\ (forall x : word, M0 x <> None -> M1 x <> None)
      /\ cell s6a_segs M1 ZP 8 (I0 + ir_next (w_r (b_w b)))
      /\ cell s6a_segs M1 (ZP + 8) 4 (ir_have (w_r (b_w b)))
      /\ cell s6a_segs M1 (ZP + 24) 8 (W + ir_put (w_r (b_w b)))
      /\ cell s6a_segs M1 (ZP + 32) 4 (ir_left (w_r (b_w b)))
      /\ cell s6a_segs M1 (S + 96) 8 (ir_hold (w_r (b_w b)))
      /\ cell s6a_segs M1 (S + 104) 4 (ir_bits (w_r (b_w b)))
      /\ cell s6a_segs M1 (S + 76) 4 (is_whave (lf_s (b_w b))) /\ 0 <= is_whave (lf_s (b_w b)) < 2 ^ 31.
  Proof using C FP.
    intros b I0 R M HM HF H20 HV Hmd C400 Hhv Hlf LF.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (NI1 & NI2 & NI3 & NI4).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (bx_d_fN v C) as DfN.
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (AmF : amem_rng FA 472) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSF : lhd (S + 7176 <= FA \/ FA + 472 <= S)).
    { unfold lhd. assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DZF : lhd (ZP + 112 <= FA \/ FA + 472 <= ZP)).
    { unfold lhd. assert (P : forall x, ZP <= x < ZP + 112 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))) as H. lia. }
      pose proof (ptw_iv ZP 112 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DNZ : lhd (NF + 40 <= ZP \/ ZP + 112 <= NF + 32)).
    { unfold lhd. assert (P : forall x, ZP <= x < ZP + 112 -> ~ (NF <= x < NF + 64)).
      { intros x Hx. pose proof (proj2 (proj2 (bx_d_sZ v C x Hx))) as H. unfold IB_NFR in H. lia. }
      pose proof (ptw_iv ZP 112 NF 64 ltac:(lia) ltac:(lia) P). lia. }
    assert (DNS : lhd (NF + 40 <= S \/ S + 7176 <= NF + 32)).
    { unfold lhd. assert (P : forall x, S <= x < S + 7176 -> ~ (NF <= x < NF + 64)).
      { intros x Hx. pose proof (proj2 (proj2 (bx_d_sS v C x Hx))) as H. unfold IB_NFR in H. lia. }
      pose proof (ptw_iv S 7176 NF 64 ltac:(lia) ltac:(lia) P). lia. }
    assert (DZS : lhd (ZP + 112 <= S \/ S + 7176 <= ZP)) by exact (bx_d_ZS v C).
    assert (DNF : lhd (NF + 40 <= FA \/ FA + 472 <= NF + 32)) by (unfold lhd; lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F25 & F3 & F4 & F22).
    pose proof HV as (V27 & V18 & V21 & V12).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & ZZ & _).
    pose proof (bm_inrng _ _ _ _ HM) as (Mrng0 & Mrng1).
    pose proof (bm_next _ _ _ _ HM) as Cnx. pose proof (bm_wsize _ _ _ _ HM) as Cws.
    destruct LF as [Lil Lnx Lib Lwl Lwb Lpt Lpl Lws Lh Lb Lwh Lwn Llb Lsn Llc Ldc Lmsg Lok].
    assert (Hhv31 : ir_have (w_r (b_w b)) < 2 ^ 31) by (destruct Mrng1 as [H0|[Hr|Hr]]; lia).
    assert (Hnx : 0 <= I0 + ir_next (w_r (b_w b)) < 2 ^ 63) by (destruct Mrng1 as [H0|[Hr|Hr]]; lia).
    assert (Hh64 : 0 <= ir_hold (w_r (b_w b)) < 2 ^ 64)
      by (assert (2 ^ ir_bits (w_r (b_w b)) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
    assert (HS4 : 0 <= Z.shiftr (S + 108) 3 < 2 ^ 64)
      by (rewrite Z.shiftr_div_pow2 by lia; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    clear Mrng1.
    destruct (lf_pre_a M R FA NF ZP S (ir_have (w_r (b_w b))) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                (ir_left (w_r (b_w b))) (W + ir_put (w_r (b_w b))) (I0 + ir_next (w_r (b_w b)))
                (is_wsize (w_s (b_w b))) (Z.shiftr (S + 108) 3) RNG
                F9 V21 V27 V18 F23 F25 V12 F22 H20
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hh64 ltac:(lia) ltac:(lia) ltac:(lia) Hnx
                ltac:(lia) HS4
                DZF DSF DZS DNZ DNS DNF AmF Am_Z Am_S Am_N ZZ ZS
                C400 ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr)
                ltac:(fsl Hfr) ltac:(fsl Hfr)
                Cnx Cws
                ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_Z _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                (fp_frame472 v RNG FP C) (fp_ZP v RNG FP) (fp_S v RNG FP) (fp_shZP v RNG FP C) (fp_shS v RNG FP C)
                (fp_nfslot v RNG FP))
      as (R1 & Hms & R1a & R1b & R1d & R1L & R1f).
    (* the spill of s4 to FA + 240: IBMEM keeps (a frame temp, apart from every CONST slot), the frame relation too *)
    set (M0 := wbytes M (zw (FA + 240)) (Z_to_le_bytes 8 (Z.shiftr (S + 108) 3))).
    assert (E01 : lfb_mem14 M FA ZP S (Z.shiftr (S + 108) 3) (I0 + ir_next (w_r (b_w b))) (ir_have (w_r (b_w b)))
                    (W + ir_put (w_r (b_w b))) (ir_left (w_r (b_w b))) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                  = lf_mem1 M0 ZP S (I0 + ir_next (w_r (b_w b))) (ir_have (w_r (b_w b))) (W + ir_put (w_r (b_w b)))
                      (ir_left (w_r (b_w b))) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))))
      by reflexivity.
    rewrite E01 in Hms. clear E01.
    assert (HM0 : IBMEM v b I0 M0)
      by exact (ibmem_ftmp v C b I0 M 240 (Z_to_le_bytes 8 (Z.shiftr (S + 108) 3)) HM ltac:(lia)
                  ltac:(rewrite length_Z_to_le_bytes; lia) ltac:(left; rewrite length_Z_to_le_bytes; lia)
                  ltac:(tb_nfs)).
    assert (HA0 : agree_out [(FA + 240, 8)] M M0).
    { unfold M0. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes in Hy. cbn [in_franges]. lia. }
    assert (MF0 : ib_mframe v M M0).
    { split; [intros x Hx; unfold M0; apply wbytes_grows, Hx|].
      intros x X1 _ _ _ _ _ _ _. apply HA0. intros Hin. cbn [in_franges] in Hin. apply X1. lia. }
    pose proof (bm_whave _ _ _ _ HM0) as Cwh0.
    unfold lhd in DZS.
    exists R1, M0. eexists. split; [exact Hms|].
    split; [exact R1a|]. split; [exact R1b|]. split; [exact R1d|]. split; [exact R1L|]. split; [exact R1f|].
    split; [exact HM0|]. split; [exact MF0|].
    split; [unfold lf_mem1; aw|].
    (* six stores over M0 (`repeat` would unfold M0's own store too) *)
    split; [intros x Hx; unfold lf_mem1; do 6 apply wbytes_grows; exact Hx|].
    rewrite (lf_s_whaveA (b_w b)). unfold lf_mem1.
    split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. lia.
  Qed.
  (* 1.3.1's two-leg proof (whave < wsize: IbA_LenFast2b.lf_pre_b; else lf_pre_a): unit-d's aside copy
     IbA_LenFast7a.v.7717fe8a *)

  (** ** The ASan premises of the contract at the call (memory M1 after the stores of lf_FA) *)
  Lemma lf_ashA : forall (b : ibst) (I0 : Z) (M M1 : word -> option byte),
    IBMEM v b I0 M -> 0 < ir_have (w_r (b_w b)) -> agree_out (lf_FA v) M M1 ->
    shbase_ok s6a_segs M1 /\ shz0 s6a_segs M1 S 7176 /\ shz0 s6a_segs M1 ZP 112
    /\ shz s6a_segs M1 (I0 + ir_next (w_r (b_w b))) (ir_have (w_r (b_w b))) /\ shz s6a_segs M1 W WN
    /\ shz0 s6a_segs M1 IB_LENFIX 2048 /\ shz0 s6a_segs M1 IB_DISTFIX 128
    /\ amem_rng (CSP - 240) 240 /\ amem_rng ZP 112 /\ amem_rng S 7176
    /\ amem_rng (I0 + ir_next (w_r (b_w b))) (ir_have (w_r (b_w b))) /\ amem_rng W WN
    /\ amem_rng IB_LENFIX 2048 /\ amem_rng IB_DISTFIX 128
    /\ rng RNG (CSP - 240) 240 /\ rng RNG ZP 112 /\ rng RNG S 7176
    /\ rng RNG (I0 + ir_next (w_r (b_w b))) (ir_have (w_r (b_w b))) /\ rng RNG W WN
    /\ rng RNG IB_LENFIX 2048 /\ rng RNG IB_DISTFIX 128 /\ rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)
    /\ rng_sh RNG ZP 112 /\ rng_sh RNG S 7176 /\ rng_sh RNG (I0 + ir_next (w_r (b_w b))) (ir_have (w_r (b_w b)))
    /\ rng_sh RNG W WN /\ rng_sh RNG IB_LENFIX 2048 /\ rng_sh RNG IB_DISTFIX 128.
  Proof using C FP.
    intros b I0 M M1 HM Hhv HA.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (NI1 & NI2 & NI3 & NI4).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & _).
    pose proof (bx_o_Z v C) as OZ. pose proof (bx_o_S v C) as OS.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & ZZ & _ & ZW & ZI & ZN & Zlf & Zdf & _).
    pose proof (bm_inrng _ _ _ _ HM) as (Mrng0 & Mrng1).
    set (a := I0 + ir_next (w_r (b_w b))) in *. set (h := ir_have (w_r (b_w b))) in *.
    (* the unread input lies in next_in's bytes or in in()'s *)
    assert (Hin : (NIN <= a /\ a + h <= NIN + NN /\ 0 < NN) \/ (INP <= a /\ a + h <= INP + INN /\ 0 < INN))
      by (destruct Mrng1 as [H0|[Hr|Hr]]; [lia | left | right]; lia).
    clear Mrng1.
    assert (Ama : amem_rng a h) by (clear - Hin Am_n Am_I; destruct Hin as [Hr|Hr]; unfold amem_rng in *; lia).
    (* lf_FA's stores miss every shadow byte and the image *)
    assert (DSH : forall P L, amem_rng P L -> 0 < L -> disj_franges (lf_FA v) (shadow_of P) (Z.of_nat (nshz P L))).
    { intros P L HP HL x Hx Hin'. cbn [in_franges lf_FA] in Hin'.
      destruct Hin' as [H|[H|[H|[]]]];
        [exact (no_shadow_in ZP 112 P L x Am_Z HP HL ltac:(lia) Hx)
        | exact (no_shadow_in S 7176 P L x Am_S HP HL ltac:(lia) Hx)
        | exact (no_shadow_in S 7176 P L x Am_S HP HL ltac:(lia) Hx)]. }
    assert (DI : disj_franges (lf_FA v) 0 AddrA.img_hi)
      by (intros x Hx Hin'; cbn [in_franges lf_FA] in Hin'; lia).
    assert (Lf0 : 0 < IB_LENFIX) by (unfold IB_LENFIX; lia). assert (Df0 : 0 < IB_DISTFIX) by (unfold IB_DISTFIX; lia).
    split; [exact (proj1 (rt_cellsA_agree (lf_FA v) M M1 HA DI (bm_rt _ _ _ _ HM)))|].
    split; [exact (shz0_agree s6a_segs (lf_FA v) M M1 S 7176 HA (DSH S 7176 Am_S ltac:(lia)) ZS)|].
    split; [exact (shz0_agree s6a_segs (lf_FA v) M M1 ZP 112 HA (DSH ZP 112 Am_Z ltac:(lia)) ZZ)|].
    split.
    { apply (shz_agree s6a_segs (lf_FA v) M M1 a h ltac:(lia) Hhv HA (DSH a h Ama Hhv)).
      destruct Hin as [(J1 & J2 & J3)|(J1 & J2 & J3)].
      - apply (shz_sub M NIN NN a h); [lia | lia | lia | lia | | exact (ZN J3)].
        clear - Am_n J3; unfold amem_rng, SHB, HIGHMEM_LO in Am_n; lia.
      - apply (shz_sub M INP INN a h); [lia | lia | lia | lia | | exact (ZI J3)].
        clear - Am_I J3; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia. }
    split; [exact (shz_agree s6a_segs (lf_FA v) M M1 W WN ltac:(lia) ltac:(lia) HA (DSH W WN Am_W ltac:(lia)) ZW)|].
    split; [exact (shz0_agree s6a_segs (lf_FA v) M M1 IB_LENFIX 2048 HA (DSH IB_LENFIX 2048 Am_lf ltac:(lia)) Zlf)|].
    split; [exact (shz0_agree s6a_segs (lf_FA v) M M1 IB_DISTFIX 128 HA (DSH IB_DISTFIX 128 Am_df ltac:(lia)) Zdf)|].
    split; [clear - Am_C; unfold amem_rng, IB_CSTK in *; lia|].
    split; [exact Am_Z|]. split; [exact Am_S|]. split; [exact Ama|]. split; [exact Am_W|].
    split; [exact Am_lf|]. split; [exact Am_df|].
    split; [apply (rng_sub RNG (CSP - IB_CSTK) IB_CSTK); [exact (fp_cstk v RNG FP) | unfold IB_CSTK; lia | lia]|].
    split; [exact (fp_ZP v RNG FP)|]. split; [exact (fp_S v RNG FP)|].
    split.
    { destruct Hin as [(J1 & J2 & J3)|(J1 & J2 & J3)].
      - apply (rng_sub RNG NIN NN); [exact (fp_nin _ _ FP J3) | lia | lia].
      - apply (rng_sub RNG INP INN); [exact (fp_inp _ _ FP J3) | lia | lia]. }
    split; [exact (fp_W v RNG FP)|].
    split; [apply (rng_sub RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)); [exact (fp_img v RNG FP) | unfold IB_LENFIX; lia | unfold IB_LENFIX; lia]|].
    split; [apply (rng_sub RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)); [exact (fp_img v RNG FP) | unfold IB_DISTFIX; lia | unfold IB_DISTFIX; lia]|].
    split; [exact (fp_img v RNG FP)|].
    split; [exact (fp_sh _ _ FP ZP 112 ltac:(left; cbn; tauto))|].
    split; [exact (fp_sh _ _ FP S 7176 ltac:(left; cbn; tauto))|].
    split.
    { destruct Hin as [(J1 & J2 & J3)|(J1 & J2 & J3)].
      - apply (rng_sh_sub RNG NIN NN a h); [exact (fp_sh _ _ FP NIN NN ltac:(right; right; split; [reflexivity | lia]))
                                           | lia | lia | lia | lia].
      - apply (rng_sh_sub RNG INP INN a h); [exact (fp_sh _ _ FP INP INN ltac:(right; left; split; [reflexivity | lia]))
                                           | lia | lia | lia | lia]. }
    split; [exact (fp_sh _ _ FP W WN ltac:(left; cbn; tauto))|].
    split; unfold rng_sh; apply (rng_sub _ _ _ _ _ (fp_shimg v RNG FP)); vm_compute; congruence.
  Qed.
End Pre.
End FXG.
