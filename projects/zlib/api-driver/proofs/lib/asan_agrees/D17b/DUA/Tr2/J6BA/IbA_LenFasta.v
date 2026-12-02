(* ZIB_A, arm group LEN (g-residue,           ,           (b)): LEN's fast path on the dsl ASan image, proved
   against the statement of inflate_fast's back-mode contract (IfBkSpec6a.inflate_fast_bk_spec6a, a Section
   hypothesis: its proof is        's,           (c)). The twin of                   
   - lf_post_partA: from inflate_fast's return to the dispatch over the call's result X (IbA_LenFast3a.lf_post), with
     IBMEM for back_fast's state (IbA_LenFast6a.ibmem_lenfastA);
   - lf_call_postA: the call (the contract at frame CSP - 240, IbA_LenFast5a.lf_pre_bkA's precondition and
     IbA_LenFast7a.lf_ashA's ASan premises), then lf_post_partA;
   - len_fast_armA: LEN's arm when have >= 6 and left >= 258, from the stores before the call
     (IbA_LenFast7a.lf_pre_anyA). The model is P's (J6BP/IbA_LenFast1p, IbA_LenFastp's inflate_fast_bk_keep). *)
(*                      (A08 speed helper,                                     ):      SPEED EDITION of         's published
   435f4f36d2734151d3947534c03b0926. Proof only; no statement changes. lia_hd (lia_k, then each hidden lhd fact, then each
   pair, over the whole context) closed three case splits in 18.5 / 9.9 / 10.1 s: each split now tries ONE cleared lia first,
   over the case's own facts and the lhd facts its write ranges need (lfw_FA, IbA_LenFast6a), then lia_hd as before; the
   three slow `cw` of ibmem_lenfastA's goals use cw_f (cw with that cleared-first side lia, lia_cw). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InffastCtxa IfSpeca.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6B Require Import IfwLayout IbFastShift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenFast1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require IfBkRunp IbA_LenFast3p IbA_LenFastp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbIn6a IbFp6a IfBkSpec6a IbA_LenFast2a IbA_LenFast3a IbA_LenFast5a IbA_LenFast6a IbA_LenFast7a.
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

(* lia with the hidden layout disjunctions (IbA_LenFast2a.lhd) shown one or two at a time *)
Local Ltac lia_hd :=
  first [ lia_k
        | match goal with H : lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia_k end
        | match goal with H1 : lhd ?P1, H2 : lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia_k end ].
(* a cell through stores elsewhere, or the last store's own *)
Local Ltac cw :=
  first [ assumption
        | apply cell_write_same; [lia | lia]
        | apply cell_write_other; [cw | lia_hd | lia_hd | lia_hd | rewrite length_Z_to_le_bytes; lia_hd
                                  | rewrite length_Z_to_le_bytes; lia_hd] ].
(*           speed edition: cw whose side goals run the given tactic t (at the call sites: a cleared lia, then lia_hd) *)
Local Ltac cw_f t :=
  first [ assumption
        | apply cell_write_same; [lia | lia]
        | apply cell_write_other; [cw_f t | t | t | t | rewrite length_Z_to_le_bytes; t
                                  | rewrite length_Z_to_le_bytes; t] ].
Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r) by reflexivity
  end.
Local Ltac fsl Hfr :=
  apply (ib_fslot _ _); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].
Local Ltac kept := unfold IfSpeca.if_kept; cbn [In]; repeat (first [left; reflexivity | right]).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Arm.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation S := (bc_S v). Local Abbreviation FA := (fa_of (bc_sp v)). Local Abbreviation CP := (bc_CP v).
  Local Abbreviation W := (bc_W v). Local Abbreviation WN := (bc_WN v). Local Abbreviation ZP := (bc_ZP v).
  Local Abbreviation NF := (bc_NF v). Local Abbreviation CSP := (bc_CSP v).

  (** ** From inflate_fast's return to the dispatch, over the call's result X *)
  Lemma lf_post_partA : forall (b : ibst) (I0 : Z) (R2 : bvmap 5 word) (M M2 : word -> option byte) (u : isu) (X : iw),
    IBMEM v b I0 M -> lf_factsA v b ->
    0 <= I0 + ir_next (w_r (b_w b)) /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) < 2 ^ 63 ->
    ir_have (w_r (b_w b)) < 2 ^ 31 ->
    back_fast (b_w b) = lf_back (lf_unshift (lf_c (b_w b)) X) ->
    ic_avail_in (w_c X) = ir_have (w_r (b_w b)) - ic_next_in (w_c X) ->
    ic_avail_out (w_c X) = ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) - ic_next_out (w_c X) ->
    ic_next_out (w_c X) <= is_wsize (w_s (b_w b)) ->
    0 <= ic_next_in (w_c X) <= ir_have (w_r (b_w b)) -> 0 <= ic_next_out (w_c X) <= WN ->
    is_lens (w_s X) = is_lens (w_s (b_w b)) -> is_work (w_s X) = is_work (w_s (b_w b)) ->
    is_codes (w_s X) = is_codes (w_s (b_w b)) -> is_wnext (w_s X) = is_wnext (w_s (b_w b)) ->
    is_sane (w_s X) = is_sane (w_s (b_w b)) ->
    0 <= is_hold (w_s X) < 2 ^ is_bits (w_s X) -> 0 <= is_bits (w_s X) < 8 ->
    agree_out (lfw_FA v) M M2 -> (forall x : word, M x <> None -> M2 x <> None) ->
    cells s6a_segs M2 W 1 1 WN (arr_get (ic_outbuf (w_c X))) ->
    cell s6a_segs M2 ZP 8 (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X)) ->
    cell s6a_segs M2 (ZP + 8) 4 (ic_avail_in (w_c X)) ->
    cell s6a_segs M2 (ZP + 24) 8 (W + ic_next_out (w_c X)) ->
    cell s6a_segs M2 (ZP + 32) 4 (ic_avail_out (w_c X)) ->
    isl_scalars_w s6a_segs IB_LENFIX IB_DISTFIX M2 S W (sfill (w_s X) u) ->
    (exists ma, cell s6a_segs M2 (ZP + 48) 8 ma) ->
    IBFIXL v R2 -> LFREGS ZP S R2 ->
    exists R3 M3, mstepsF s6a_segs RNG (mkst R2 (zw lf_A) M2 s6a_rom) (mkst R3 (zw pcb_disp) M3 s6a_rom)
      /\ ib_mframe v M M3 /\ IBMEM v (bset_w b (back_fast (b_w b))) I0 M3
      /\ IBHEAD v (back_fast (b_w b)) R3 /\ IBVARS v (back_fast (b_w b)) R3
      (* zlib 1.4 (unit-d           ): the head's spill of left at + 0x374, before the dispatch *)
      /\ cell s6a_segs M3 (FA + 392) 8 (ir_left (w_r (back_fast (b_w b)))).
  Proof using C FP.
    intros b I0 R2 M M2 u X HM LF Hnx63 Hhv31 EB Ehv' Elf' Hout' Pnin Pnout El Ew Ec Ewn Es Ph Pb
      HA12 HG12 Pout Q0 Q8 Q24 Q32 Pisl Pmsg HF2 HL2.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR, IB_CSTK in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (AmF : amem_rng FA 472) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    (* the layout, each disjunction hidden from lia *)
    assert (DSF : lhd (S + 7176 <= FA \/ FA + 472 <= S)).
    { unfold lhd. assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DZF : lhd (ZP + 112 <= FA \/ FA + 472 <= ZP)).
    { unfold lhd. assert (P : forall x, ZP <= x < ZP + 112 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))) as H. lia. }
      pose proof (ptw_iv ZP 112 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DWF : lhd (W + WN <= FA \/ FA + 472 <= W)).
    { unfold lhd. assert (P : forall x, W <= x < W + WN -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sW v C x Hx))) as H. lia. }
      pose proof (ptw_iv W WN FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DNZ : lhd (NF + 40 <= ZP \/ ZP + 112 <= NF + 32)).
    { unfold lhd. assert (P : forall x, ZP <= x < ZP + 112 -> ~ (NF <= x < NF + 64)).
      { intros x Hx. pose proof (proj2 (proj2 (bx_d_sZ v C x Hx))) as H. unfold IB_NFR in H. lia. }
      pose proof (ptw_iv ZP 112 NF 64 ltac:(lia) ltac:(lia) P). lia. }
    assert (DNS : lhd (NF + 40 <= S \/ S + 7176 <= NF + 32)).
    { unfold lhd. assert (P : forall x, S <= x < S + 7176 -> ~ (NF <= x < NF + 64)).
      { intros x Hx. pose proof (proj2 (proj2 (bx_d_sS v C x Hx))) as H. unfold IB_NFR in H. lia. }
      pose proof (ptw_iv S 7176 NF 64 ltac:(lia) ltac:(lia) P). lia. }
    assert (DNW : lhd (NF + 40 <= W \/ W + WN <= NF + 32)).
    { unfold lhd. assert (P : forall x, W <= x < W + WN -> ~ (NF <= x < NF + 64)).
      { intros x Hx. pose proof (proj2 (proj2 (bx_d_sW v C x Hx))) as H. unfold IB_NFR in H. lia. }
      pose proof (ptw_iv W WN NF 64 ltac:(lia) ltac:(lia) P). lia. }
    assert (DSc : lhd (S + 7176 <= CSP - 16384 \/ CSP <= S)).
    { unfold lhd. assert (P : forall x, S <= x < S + 7176 -> ~ (CSP - 16384 <= x < CSP - 16384 + 16384)).
      { intros x Hx. pose proof (proj1 (bx_d_sS v C x Hx)) as H. unfold IB_CSTK in H. lia. }
      pose proof (ptw_iv S 7176 (CSP - 16384) 16384 ltac:(lia) ltac:(lia) P). lia. }
    assert (DNF : lhd (NF + 40 <= FA \/ FA + 472 <= NF + 32))
      by (pose proof (bx_d_fN v C) as H; unfold IB_NFR in H; unfold lhd; lia).
    assert (DfC : lhd (CSP <= FA \/ bc_sp v <= CSP - 16384))
      by (pose proof (bx_d_fC v C) as H; unfold IB_CSTK in H; exact H).
    assert (DZS : lhd (ZP + 112 <= S \/ S + 7176 <= ZP)) by exact (bx_d_ZS v C).
    assert (DSW : lhd (S + 7176 <= W \/ W + WN <= S)) by exact (bx_d_SW v C).
    pose proof LF as [Lil Lnx Lib Lwl Lwb Lpt Lpl Lws Lh Lb Lwh Lwn Llb Lsn Llc Ldc Lmsg Lok].
    pose proof HF2 as (F2 & F8 & F9 & F23 & F25 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & ZZ & _).
    (* the scalars inflate_fast leaves *)
    pose proof (islw_hold s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qh.
    pose proof (islw_bits s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qb.
    pose proof (islw_mode s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qmd.
    pose proof (islw_last s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qlast.
    pose proof (islw_wsize s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qws.
    pose proof (islw_whave s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qwh.
    pose proof (islw_window s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qwp.
    pose proof (islw_lencode s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qlc.
    pose proof (islw_distcode s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qdc.
    pose proof (islw_lenbits s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qlb.
    pose proof (islw_distbits s6a_segs IB_LENFIX IB_DISTFIX M2 S W _ Pisl) as Qdb.
    cbn [sfill is_hold is_bits is_mode is_last is_wsize is_whave is_lencode is_distcode is_lenbits is_distbits]
      in Qh, Qb, Qmd, Qlast, Qws, Qwh, Qlc, Qdc, Qlb, Qdb.
    assert (Hh8 : 2 ^ is_bits (w_s X) <= 2 ^ 8) by (clear - Pb; apply Z.pow_le_mono_r; lia).
    (* what the writes miss *)
    (* zlib 1.4 (unit-d           ): lfw_FA's frame zone is left's slot FA + 392 (1.3.1: put's, FA + 288) *)
    assert (DjF : forall o, 0 <= o -> o + 8 <= 392 \/ 400 <= o -> o + 8 <= 472 -> disj_franges (lfw_FA v) (FA + o) 8).
    { intros o O1 O2 O3 x Hx Hin. cbn [in_franges lfw_FA] in Hin.
      destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]];
        first [ (clear - Hx O1 O2 O3 H DfC DZF DSF DWF DNF Fa1 Fa2; unfold lhd in *; lia) | lia_hd ]. }
    assert (DjS : forall a n, S <= a -> a + n <= S + 7176 ->
                  (a + n <= S + 8 \/ (S + 12 <= a /\ a + n <= S + 76) \/ (S + 80 <= a /\ a + n <= S + 96)
                   \/ S + 108 <= a) -> disj_franges (lfw_FA v) a n).
    { intros a n J1 J2 J3 x Hx Hin. cbn [in_franges lfw_FA] in Hin.
      destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]];
        first [ (clear - Hx J1 J2 J3 H DSc DZS DSW DSF DNS; unfold lhd in *; lia) | lia_hd ]. }
    assert (DSHW : forall P L, amem_rng P L -> 0 < L -> disj_franges (lfw_FA v) (shadow_of P) (Z.of_nat (nshz P L))).
    { intros P L HP HL x Hx Hin. cbn [in_franges lfw_FA] in Hin.
      destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]].
      - exact (no_shadow_in (CSP - 16384) 16384 P L x Am_C HP HL ltac:(lia) Hx).
      - exact (no_shadow_in ZP 112 P L x Am_Z HP HL ltac:(lia) Hx).
      - exact (no_shadow_in S 7176 P L x Am_S HP HL ltac:(lia) Hx).
      - exact (no_shadow_in S 7176 P L x Am_S HP HL ltac:(lia) Hx).
      - exact (no_shadow_in S 7176 P L x Am_S HP HL ltac:(lia) Hx).
      - exact (no_shadow_in W WN P L x Am_W HP HL ltac:(lia) Hx).
      - exact (no_shadow_in FA (bc_sp v - FA) P L x Am_F HP HL ltac:(lia) Hx).
      - exact (no_shadow_in NF 64 P L x Am_N HP HL ltac:(lia) Hx). }
    assert (T12 : forall a (w0 : nat) v0, cell s6a_segs M a w0 v0 -> 0 <= a -> a + Z.of_nat w0 <= 2 ^ 64 ->
                  disj_franges (lfw_FA v) a (Z.of_nat w0) -> cell s6a_segs M2 a w0 v0).
    { intros a w0 v0 H Ha Haw Hd. exact (cell_agree_out s6a_segs _ _ _ a w0 v0 HA12 Hd Ha Haw H). }
    (* the leg's inputs in M2 *)
    (* zlib 1.4 (unit-d           ): lf_post's frame cells (the in() pointer at 400 and mode's shadow address at
       360 instead of CP and S + 144) *)
    assert (C152 : cell s6a_segs M2 (FA + 152) 8 (ZP + 24)) by (apply T12; [fsl Hfr | lia | lia | apply DjF; lia]).
    assert (C248 : cell s6a_segs M2 (FA + 248) 8 (shadow_of ZP)) by (apply T12; [fsl Hfr | lia | lia | apply DjF; lia]).
    assert (C400 : cell s6a_segs M2 (FA + 400) 8 AddrA.f_ib_in)
      by (apply T12; [fsl Hfr | lia | lia | apply DjF; lia]).
    assert (C144 : cell s6a_segs M2 (FA + 144) 8 (S + 96)) by (apply T12; [fsl Hfr | lia | lia | apply DjF; lia]).
    assert (C160 : cell s6a_segs M2 (FA + 160) 8 (S + 104)) by (apply T12; [fsl Hfr | lia | lia | apply DjF; lia]).
    assert (C360 : cell s6a_segs M2 (FA + 360) 8 (shadow_of (S + 8)))
      by (apply T12; [fsl Hfr | lia | lia | apply DjF; lia]).
    (* put's spill slot: the leg does not write it (put stays in a2), so IBMEM's SOME value is still there *)
    assert (Cput2 : exists p0, cell s6a_segs M2 (FA + 296) 8 p0)
      by (destruct (bm_put _ _ _ _ HM) as (p0 & Cp0); exists p0; apply T12; [exact Cp0 | lia | lia | apply DjF; lia]).
    pose proof (shz0_agree s6a_segs (lfw_FA v) M M2 ZP 112 HA12 (DSHW ZP 112 Am_Z ltac:(lia)) ZZ) as ZZ2.
    pose proof (shz0_agree s6a_segs (lfw_FA v) M M2 S 7176 HA12 (DSHW S 7176 Am_S ltac:(lia)) ZS) as ZS2.
    assert (WF : forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M2 x <> None)
      by (intros x Hx; apply HG12, (bm_map_f _ _ _ _ HM); lia).
    assert (WNx : forall x : word, NF + 32 <= bv_unsigned x < NF + 40 -> M2 x <> None)
      by (intros x Hx; apply HG12, (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia).
    destruct (lf_post RNG M2 R2 FA NF ZP S (W + ic_next_out (w_c X))
                (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X)) (ic_avail_out (w_c X)) (ic_avail_in (w_c X))
                (is_hold (w_s X)) (is_bits (w_s X))
                F9 F23 F25 HL2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia)
                DZF DSF DNZ DNS DNF AmF Am_Z Am_S Am_N ZZ2 ZS2 C152 C248 C400 C144 C160 C360
                Q24 Q0 Q32 Q8 Qh Qb WNx WF
                (fp_frame472 v RNG FP C) (fp_ZP v RNG FP) (fp_S v RNG FP) (fp_shZP v RNG FP C) (fp_shS v RNG FP C)
                (fp_nfslot v RNG FP))
      as (R3 & Hms3 & R3_26 & R3_22 & R3_19 & R3_21 & R3_27 & R3_18 & R3_12 & R3f).
    set (M3 := wbytes (wbytes M2 (zw (NF + 32)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X))))
                      (zw (FA + 392)) (Z_to_le_bytes 8 (ic_avail_out (w_c X)))) in *.
    set (w' := lf_back (lf_unshift (lf_c (b_w b)) X)) in *.
    (* the two stores after the call: next's slot, then the head's spill of left *)
    assert (HA23 : agree_out [(NF + 32, 8); (FA + 392, 8)] M2 M3).
    { unfold M3. apply agree_out_wbytes; [apply agree_out_wbytes; [apply agree_out_refl | lia | | ] | lia | |].
      all: try (rewrite length_Z_to_le_bytes; lia).
      all: intros x Hx; rewrite length_Z_to_le_bytes in Hx; cbn [in_franges]; lia. }
    assert (HA3 : agree_out (lfw_FA v) M M3).
    { unfold M3. apply agree_out_wbytes; [apply agree_out_wbytes; [exact HA12 | lia | | ] | lia | |].
      all: try (rewrite length_Z_to_le_bytes; lia).
      all: intros x Hx; rewrite length_Z_to_le_bytes in Hx; cbn [in_franges lfw_FA]; lia. }
    assert (HG3 : forall x : word, M x <> None -> M3 x <> None)
      by (intros x Hx; unfold M3; repeat apply wbytes_grows; exact (HG12 x Hx)).
    (* the state block and the window, for back_fast's state *)
    pose proof (ibarrs_agree v (lfw_FA v) (w_s (b_w b)) M M2 ltac:(lia) ltac:(lia) HA12
                  ltac:(apply DjS; lia) ltac:(apply DjS; lia) (bm_arrs _ _ _ _ HM)) as Arr2.
    assert (Arr2' : ibarrs v (w_s w') M2)
      by (apply (ibarrs_same v (w_s (b_w b))); [exact El | exact Ew | exact Ec | exact Ewn | exact Es | exact Arr2]).
    assert (SF2 : ib_sfields v (w_s w') M2).
    { unfold ib_sfields.
      split; [exact Qmd|]. split; [exact Qlast|]. split; [exact Qws|]. split; [exact Qwh|]. split; [exact Qwp|].
      split; [exact Pout|].
      split; [|exact Arr2'].
      intros _. rewrite !ib_codeptr_addrA.
      split; [exact Qlc|]. split; [exact Qdc|]. split; [exact Qlb|]. split; [exact Qdb|].
      intros o _. destruct Arr2' as (_ & _ & _ & _ & _ & Cc & _). exact Cc. }
    assert (SF3 : ib_sfields v (w_s w') M3).
    { apply (sf_agree v (w_s w') M2 M3 [(NF + 32, 8); (FA + 392, 8)] C SF2 HA23).
      intros a n Ha x Hx Hin. cbn [in_franges] in Hin.
      destruct Ha as [Ha|Ha]; destruct Hin as [H|[H|[]]];
        first [ (clear - Ha Hx H DNS DSF DNW DWF; unfold lhd in *; lia) | lia_hd ]. }
    exists R3, M3. split; [exact Hms3|].
    rewrite EB.
    split.
    { split; [exact HG3|]. intros x X1 X2 X3 X4 X5 X6 X7 X8. apply HA3. intros Hin. cbn [in_franges lfw_FA] in Hin.
      destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]];
        [apply X3 | apply X6 | apply X5 | apply X5 | apply X5 | apply X8 | apply X1 | apply X2];
        clear - H Fa1 Fa2; try unfold IB_CSTK; lia. }
    split.
    { apply (ibmem_lenfastA v C b I0 M M3 w' HM HA3 HG3 SF3).
      - destruct Cput2 as (p0 & Cp0). exists p0. unfold M3. cw_f ltac:(first [ (clear - DNF DNZ DZF Fa1 Fa2 CZ1 CZ2 CZ3 CNF1 CNF2 CNF3 Csp1 Csp2 Csp3 Csp4;
                                         unfold lhd in *; lia) | lia_hd ]).
      - change (ir_next (w_r w')) with (ic_next_in (w_c X) + ir_next (w_r (b_w b))).
        replace (I0 + (ic_next_in (w_c X) + ir_next (w_r (b_w b))))
          with (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X)) by lia.
        unfold M3. cw_f ltac:(first [ (clear - DNF DNZ DZF Fa1 Fa2 CZ1 CZ2 CZ3 CNF1 CNF2 CNF3 Csp1 Csp2 Csp3 Csp4;
                                         unfold lhd in *; lia) | lia_hd ]).
      - destruct Pmsg as (ma & Cm). exists ma. unfold M3. cw_f ltac:(first [ (clear - DNF DNZ DZF Fa1 Fa2 CZ1 CZ2 CZ3 CNF1 CNF2 CNF3 Csp1 Csp2 Csp3 Csp4;
                                         unfold lhd in *; lia) | lia_hd ]).
      - reflexivity.
      - change (ir_next (w_r w')) with (ic_next_in (w_c X) + ir_next (w_r (b_w b))). lia.
      - change (ir_have (w_r w')) with (ic_avail_in (w_c X)). lia.
      - change (ir_next (w_r w')) with (ic_next_in (w_c X) + ir_next (w_r (b_w b))).
        change (ir_have (w_r w')) with (ic_avail_in (w_c X)). lia. }
    split.
    { split; [|split].
      - unfold IBFIX. rewrite R3_22. keepr. repeat split; first [assumption | reflexivity].
      - exact R3_26.
      - rewrite R3_19. reflexivity. }
    split.
    { unfold IBVARS. cbv zeta. split; [rewrite R3_27; reflexivity|]. split; [rewrite R3_18; reflexivity|].
      split; [rewrite R3_21; reflexivity|]. rewrite R3_12; reflexivity. }
    change (ir_left (w_r w')) with (ic_avail_out (w_c X)). unfold M3. apply cell_write_same; lia.
  Qed.

  Hypothesis IFB : inflate_fast_bk_spec6a RNG.

  (** ** From inflate_fast's entry to the dispatch *)
  Lemma lf_call_postA : forall (b : ibst) (I0 : Z) (R1 : bvmap 5 word) (M M1 : word -> option byte) (u : isu),
    IBMEM v b I0 M -> lf_factsA v b ->
    ir_put (w_r (back_fast (b_w b))) <= is_wsize (w_s (b_w b)) ->
    0 <= I0 + ir_next (w_r (b_w b)) /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) < 2 ^ 63 ->
    ir_have (w_r (b_w b)) < 2 ^ 31 -> 6 <= ir_have (w_r (b_w b)) -> 258 <= ir_left (w_r (b_w b)) ->
    iff_pre_bkA s6a_segs IB_LENFIX IB_DISTFIX RODA_LO RODA_HI AddrA.img_hi M1 (CSP - 240) (zw lf_A)
      (sfill (lf_s (b_w b)) u) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)) ZP S (I0 + ir_next (w_r (b_w b))) W ->
    agree_out (lf_FA v) M M1 -> (forall x : word, M x <> None -> M1 x <> None) ->
    IBFIXL v R1 -> getr R1 1 = zw lf_A -> getr R1 10 = zw ZP -> getr R1 11 = zw (is_wsize (w_s (b_w b))) ->
    LFREGS ZP S R1 ->
    exists R3 M3, mstepsF s6a_segs RNG (mkst R1 (zw AddrA.f_inflate_fast) M1 s6a_rom) (mkst R3 (zw pcb_disp) M3 s6a_rom)
      /\ ib_mframe v M M3 /\ IBMEM v (bset_w b (back_fast (b_w b))) I0 M3
      /\ IBHEAD v (back_fast (b_w b)) R3 /\ IBVARS v (back_fast (b_w b)) R3
      /\ cell s6a_segs M3 (FA + 392) 8 (ir_left (w_r (back_fast (b_w b)))).
  Proof using C FP IFB.
    intros b I0 R1 M M1 u HM LF Hout Hnx63 Hhv31 Hhv Hlf B HA1 HG1 HF1 R1a R1b R1d HL1.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof LF as [Lil Lnx Lib Lwl Lwb Lpt Lpl Lws Lh Lb Lwh Lwn Llb Lsn Llc Ldc Lmsg Lok].
    pose proof (IbA_LenFast3p.lf_s_proj (b_w b)) as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13
                                                     & P14 & P15).
    destruct (lf_ashA v C RNG FP b I0 M M1 HM ltac:(lia) HA1)
      as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19
          & A20 & A21 & A22 & A23 & A24 & A25 & A26 & A27 & A28).
    assert (Lin : arr_len (ic_input (ib_normc (lf_c (b_w b)))) = ir_have (w_r (b_w b))).
    { unfold ib_normc, lf_c. cbn [ic_input ic_next_in icset_next_in icset_input icset_avail_out icset_next_out
                                   icset_outbuf icset_avail_in]. rewrite arr_len_init. lia. }
    assert (Lout : arr_len (ic_outbuf (ib_normc (lf_c (b_w b)))) = WN).
    { unfold ib_normc, lf_c. cbn [ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf
                                   icset_avail_in]. rewrite P5. exact Lwl. }
    pose proof (IFB M1 (CSP - 240) (zw lf_A) (sfill (lf_s (b_w b)) u) (ib_normc (lf_c (b_w b))) (lf_r (b_w b))
                  ZP S (I0 + ir_next (w_r (b_w b))) W R1) as HI.
    rewrite Lin, Lout in HI.
    assert (Hir : 0 <= ir_out (lf_r (b_w b)) < 2 ^ 32) by (cbn [lf_r ir_out irset_out]; rewrite P3; lia).
    assert (H2 : getr R1 2 = zw (CSP - 240 + 240)) by (rewrite (proj1 HF1); f_equal; lia).
    assert (H11 : getr R1 11 = zw (ir_out (lf_r (b_w b)))) by (cbn [lf_r ir_out irset_out]; rewrite P3; exact R1d).
    assert (Hok : IfBkRunp.ff_ok_bk (sfill (lf_s (b_w b)) u) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)) = true)
      by (rewrite ff_ok_bk_sfill; exact Lok).
    destruct (HI B A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 A21 A22 A23 A24 A25 A26
                A27 A28 Hir R1a H2 R1b H11 Hok)
      as (R2 & M2 & Hms2 & R2sp & R2k & HP).
    clear HI.
    (* the model's facts about the call *)
    pose proof (IbA_LenFastp.inflate_fast_bk_keep (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)))
      as (K0 & K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14).
    pose proof (inflate_fast_bk_avail_in (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b))
                  ltac:(cbn [ib_normc lf_c ic_avail_in icset_next_in icset_input icset_avail_out icset_next_out
                             icset_outbuf icset_avail_in]; lia)) as Ain.
    pose proof (inflate_fast_bk_avail_out (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b))
                  ltac:(cbn [ib_normc lf_c ic_avail_out icset_next_in icset_input icset_avail_out icset_next_out
                             icset_outbuf icset_avail_in]; lia)) as Aout.
    pose proof (back_fast_normc (b_w b)) as EB.
    pose proof (inflate_fast_bk_sfill (lf_s (b_w b)) u (ib_normc (lf_c (b_w b))) (lf_r (b_w b))) as ES.
    (* both results as bound variables (generalize, not remember: remember leaves a let the kernel unfolds) *)
    revert K0 K1 K2 K3 K4 K5 K6 K7 K8 K9 K10 K11 K12 K13 K14 Ain Aout EB ES HP.
    generalize (inflate_fast_bk (mkW (sfill (lf_s (b_w b)) u) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)))) as W1.
    generalize (inflate_fast_bk (mkW (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)))) as X.
    intros X W1 K0 K1 K2 K3 K4 K5 K6 K7 K8 K9 K10 K11 K12 K13 K14 Ain Aout EB ES HP. subst W1.
    unfold FPOST_bkA in HP. cbv zeta in HP. cbn [w_s w_c w_r] in HP.
    destruct HP as (Er & Ein & _ & Eol & Eob & Pout & Q0 & Q8 & Q24 & Q32 & Pisl & Pmsg & PA & PG & Pnin & Pnout & Ph & Pb).
    rewrite Lout in Eol, Pout, Pnout, PA. rewrite Lin in Pnin.
    cbn [ib_normc lf_c ic_next_in ic_avail_in ic_next_out ic_avail_out icset_next_in icset_input icset_avail_out
         icset_next_out icset_outbuf icset_avail_in] in Ain, Aout.
    assert (Ehv' : ic_avail_in (w_c X) = ir_have (w_r (b_w b)) - ic_next_in (w_c X)).
    { rewrite Ain, Z.add_0_l. apply wrap32_id. lia. }
    assert (Hout' : ic_next_out (w_c X) <= is_wsize (w_s (b_w b))) by (rewrite EB in Hout; exact Hout).
    assert (Elf' : ic_avail_out (w_c X) = ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) - ic_next_out (w_c X)).
    { rewrite Aout. apply wrap32_id. lia. }
    clear Ain Aout.
    rewrite Z.add_0_r in Q0.
    cbn [sfill is_hold is_bits] in Ph, Pb.
    (* the call's writes and the stores before it, as lfw_FA *)
    assert (HA12 : agree_out (lfw_FA v) M M2).
    { apply (agree_out_trans _ M M1 M2).
      - eapply agree_out_weaken; [exact HA1|]. intros x Hx. cbn [in_franges lf_FA] in Hx. cbn [in_franges lfw_FA].
        destruct Hx as [H|[H|[H|[]]]]; [right; left | do 3 right; left | do 4 right; left]; lia.
      - eapply agree_out_weaken; [exact PA|]. intros x Hx. unfold InffastCtxa.FFall in Hx.
        cbn [in_franges] in Hx. cbn [in_franges lfw_FA].
        destruct Hx as [H|[H|[H|[H|[H|[H|[H|[]]]]]]]];
          [left | do 5 right; left | right; left | right; left | right; left | do 2 right; left | do 4 right; left];
          lia. }
    assert (HG12 : forall x : word, M x <> None -> M2 x <> None) by (intros x Hx; apply PG, HG1, Hx).
    (* strm->msg: kept, or a stored pointer *)
    assert (Pmsg' : exists ma, cell s6a_segs M2 (ZP + 48) 8 ma).
    { destruct Pmsg as [(_ & Hk) | (p & Cp & _)]; [|exists p; exact Cp].
      destruct (bm_zs _ _ _ _ HM) as ((ma & Cm) & _). exists ma.
      pose proof (bx_d_ZS v C) as DZS.
      assert (Cm1 : cell s6a_segs M1 (ZP + 48) 8 ma).
      { eapply cell_agree_out; [exact HA1 | | lia | lia | exact Cm].
        intros x Hx Hin. change (Z.of_nat 8) with 8 in Hx. cbn [in_franges lf_FA] in Hin. lia. }
      eapply (cell_agree_out s6a_segs [(0, ZP + 48); (ZP + 56, 2 ^ 64 - (ZP + 56))]); [ | | lia | lia | exact Cm1].
      - intros x Hx. apply Hk. pose proof (u64_range x). cbn [in_franges] in Hx. lia.
      - intros x Hx Hin. change (Z.of_nat 8) with 8 in Hx. cbn [in_franges] in Hin. lia. }
    assert (HF2 : IBFIXL v R2).
    { destruct HF1 as (F2 & F8 & F9 & F23 & F24 & F3 & F4).
      split; [rewrite R2sp; f_equal; lia|].
      rewrite !R2k by kept. repeat split; assumption. }
    assert (HL2 : LFREGS ZP S R2) by (unfold LFREGS; rewrite !R2k by kept; exact HL1).
    assert (Pnin' : 0 <= ic_next_in (w_c X) <= ir_have (w_r (b_w b))) by (clear - Pnin; lia).
    destruct (lf_post_partA b I0 R2 M M2 u X HM LF Hnx63 Hhv31 EB Ehv' Elf' Hout' Pnin' Pnout
                (eq_trans K11 P11) (eq_trans K12 P12) (eq_trans K10 P10) (eq_trans K4 P4) (eq_trans K13 P13) Ph Pb
                HA12 HG12 Pout Q0 Q8 Q24 Q32 Pisl Pmsg' HF2 HL2)
      as (R3 & M3 & Hms3 & HMF & HM3 & HH3 & HV3 & HC3).
    exists R3, M3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ Hms2 Hms3)|].
    split; [exact HMF|]. split; [exact HM3|]. split; [exact HH3|]. split; [exact HV3 | exact HC3].
  Qed.

  (** ** The arm. zlib 1.4 (unit-d           ): LEN's entry is IbArmL6a's: s4 = (S + 108) >> 3 and s10 = in() *)
  Theorem len_fast_armA : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R ->
    (getr R 20 = zw (Z.shiftr (bc_S v + 108) 3) /\ getr R 26 = zw AddrA.f_ib_in) ->
    IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = LEN ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) ->
    6 <= ir_have (w_r (b_w b)) -> 258 <= ir_left (w_r (b_w b)) -> lf_factsA v b ->
    (* the fast path stays in the window's free room (the invariant's preservation over back_fast needs it too) *)
    ir_put (w_r (back_fast (b_w b))) <= is_wsize (w_s (b_w b)) ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm LEN)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.
  Proof using C FP IFB.
    intros b I0 R M HM HF (H20 & _) HV Hmd C400 Hhv Hlf LF Hout.
    destruct (lf_pre_anyA v C RNG FP b I0 R M HM HF H20 HV Hmd C400 Hhv Hlf LF)
      as (R1 & M0 & M1 & Hms1 & R1a & R1b & R1d & R1L & R1f & HM0 & MF0 & HA1 & HG1 & C0 & C8 & C24 & C32 & C80 & C88
          & C64 & Hwh1).
    pose proof LF as [Lil Lnx Lib Lwl Lwb Lpt Lpl Lws Lh Lb Lwh Lwn Llb Lsn Llc Ldc Lmsg Lok].
    pose proof (bm_inrng _ _ _ _ HM) as (Mrng0 & Mrng1).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (NI1 & NI2 & NI3 & NI4).
    assert (Hhv31 : ir_have (w_r (b_w b)) < 2 ^ 31) by (destruct Mrng1 as [H0|[Hr|Hr]]; lia).
    assert (Hnx63 : 0 <= I0 + ir_next (w_r (b_w b)) /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) < 2 ^ 63)
      by (destruct Mrng1 as [H0|[Hr|Hr]]; lia).
    destruct (lf_pre_bkA v C b I0 M0 M1 HM0 Hmd ltac:(lia) Hlf Lil Lnx Lib Lwl Lwb Lpt Lpl Lws Lh Lb Lwh Lwn
                (proj1 Llb) (proj2 Llb) Lsn Llc Ldc HA1 HG1 C0 C8 C24 C32 C80 C88 C64 Hwh1) as [u B].
    assert (HF1 : IBFIXL v R1).
    { pose proof HF as (F2 & F8 & F9 & F23 & F25 & F3 & F4 & _).
      unfold IBFIXL. rewrite !R1f by reflexivity. repeat split; assumption. }
    (* from the spill's memory M0 on (IBMEM holds there; the spill is a frame store, inside ib_mframe's frame) *)
    destruct (lf_call_postA b I0 R1 M0 M1 u HM0 LF Hout Hnx63 Hhv31 Hhv Hlf B HA1 HG1 HF1 R1a R1b R1d R1L)
      as (R3 & M3 & Hms3 & HMF & HM3 & HH3 & HV3 & HC3).
    exists R3, M3, pcb_disp.
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ Hms1 Hms3)|].
    rewrite (back_step_len_fast b Hmd Hhv Hlf). unfold ib_arm_post. cbv beta iota.
    split; [exact (ib_mframe_trans v M M0 M3 MF0 HMF)|]. split; [reflexivity|]. split; [exists I0; exact HM3|].
    cbn [b_w bset_w]. split; [exact HH3|]. split; [exact HV3 | exact HC3].
  Qed.
End Arm.
End FXG.
