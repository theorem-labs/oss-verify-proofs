(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU GzipOutputCtxAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputTableInputAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputCtxAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputMemAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflMemS6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwhookA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwLmA.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section Win.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).
  Local Notation vw W N := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwLmA.vwinA v W N).

   
  Lemma ictx_winA : forall W N, ictxA v -> ca_WB v = 0 -> ca_WN v = 0 ->
    0 < W -> W mod 16 = 0 -> 0 < N <= 2 ^ 23 -> N mod 8 = 0 -> W + N < 2 ^ 63 -> AddrAUS.img_hi <= W ->
    amem_rng W N -> W + N <= CS -> CSP <= FA -> (NF + IA_NFR <= W \/ W + N <= NF) ->
    sep ZP 112 W N -> sep S 7176 W N -> (0 < NI -> sep I0 NI W N) -> (0 < NO -> sep P0 NO W N) ->
    ictxA (vw W N).
  Proof using .
    intros W N C EWB EWN W0 W16 HN N8 W63 WIMG WAM WCS WFA WNF DZ DS DI DP.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_CSP v C) as (CC1 & CC2 & CC3).
    pose proof (ia_d_fC v C) as DFC. pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2).
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    unfold IA_SAVE, IA_CSTK, IA_NFR in *.
    constructor; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwLmA.vwinA ca_sp ca_R0 ca_ZP ca_S ca_I0 ca_P0 ca_WB
                      ca_NI ca_NO ca_WN ca_flush ca_TOT0 ca_fa ca_ff ca_opq ca_NF ca_CSP ca_SCR ca_FK].
    all: first [ exact (ia_ret v C) | exact (ia_sp v C) | exact (ia_NF v C) | exact (ia_CSP v C) | exact (ia_ZP v C)
               | exact (ia_S v C) | exact (ia_I0 v C) | exact (ia_P0 v C) | exact (ia_flush v C) | exact (ia_TOT0 v C)
               | exact (ia_hooks v C) | exact (ia_d_fN v C) | exact (ia_d_fC v C) | exact (ia_d_NC v C)
               | exact (ia_d_sZ v C) | exact (ia_d_sS v C) | exact (ia_d_sI v C) | exact (ia_d_sP v C)
               | exact (ia_d_ZS v C) | exact (ia_d_ZI v C) | exact (ia_d_ZO v C) | exact (ia_d_SI v C)
               | exact (ia_d_SP v C) | exact (ia_d_IP v C) | exact (ia_o_Z v C) | exact (ia_o_S v C)
               | exact (ia_o_I v C) | exact (ia_output_location v C) | exact (ia_sh_CN v C) | exact (ia_CShi v C)
               | exact (ia_FK v C) | idtac ].
    all: try unfold IA_SAVE, IA_CSTK, IA_NFR.
    -   split; [lia|]. split; [lia|]. right. lia.
    -   intros x Hx. split; [lia|]. split; [lia|]. lia.
    - exact DZ.
    - exact DS.
    - exact DI.
    - exact DP.
    - intros _. exact WIMG.
    - pose proof (ia_am v C) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13).
      repeat split; try assumption. intros _. exact WAM.
    - intros P len HP. pose proof (ia_sh_Cx v C) as SX.
      destruct HP as [E|[E|[E|[E|[E|[E|[E|E]]]]]]];
        [ apply SX; left; exact E | apply SX; right; left; exact E | apply SX; do 2 right; left; exact E
        | apply SX; do 3 right; left; exact E | | apply SX; do 5 right; left; exact E
        | apply SX; do 6 right; left; exact E | apply SX; do 7 right; exact E ].
      injection E as -> ->. right.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflMemS6a.nshz8S by (Z.to_euclidean_division_equations; lia).
      unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.to_euclidean_division_equations. lia.
    - Z.to_euclidean_division_equations. lia.
  Qed.

  Lemma iafp_winA : forall W N RNG RNG', IAFP v RNG -> ITreeAU2.fp_le RNG RNG' ->
    rng RNG' W N -> rng RNG' (shadow_of W) (Z.of_nat (nshz W N)) -> IAFP (vw W N) RNG'.
  Proof using .
    intros W N RNG RNG' FP LE RW RS. destruct FP as [Fo Fi Fp Fw Fimg Fsh Fsi Fwi Fwo input_end].
    constructor; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwLmA.vwinA ca_sp ca_R0 ca_ZP ca_S ca_I0 ca_P0 ca_WB
                      ca_NI ca_NO ca_WN ca_flush ca_TOT0 ca_fa ca_ff ca_opq ca_NF ca_CSP ca_SCR ca_FK].
    - intros P L HP. exact (ITreeAU2.rng_fp_le _ _ _ _ LE (Fo P L HP)).
    - intros H. exact (ITreeAU2.rng_fp_le _ _ _ _ LE (Fi H)).
    - intros H. exact (ITreeAU2.rng_fp_le _ _ _ _ LE (Fp H)).
    - intros _. exact RW.
    - exact (ITreeAU2.rng_fp_le _ _ _ _ LE Fimg).
    - intros P L [H|[H|[H|(E & H)]]].
      + exact (ITreeAU2.rng_fp_le _ _ _ _ LE (Fsh P L (or_introl H))).
      + exact (ITreeAU2.rng_fp_le _ _ _ _ LE (Fsh P L (or_intror (or_introl H)))).
      + exact (ITreeAU2.rng_fp_le _ _ _ _ LE (Fsh P L (or_intror (or_intror (or_introl H))))).
      + injection E as -> ->. exact RS.
    - exact (ITreeAU2.rng_fp_le _ _ _ _ LE Fsi).
    -  
      intros P n A B D. exact (ITreeAU2.rng_fp_le _ _ _ _ LE (Fwi P n A B D)).
    - intros P n A B D. exact (ITreeAU2.rng_fp_le _ _ _ _ LE (Fwo P n A B D)).
    - exact input_end.
  Qed.
End Win.

 
  Lemma mapped_of_wrA : forall (m : word -> option byte) A n P k, Mem.wr_at psegsAUS m A n -> AddrAUS.img_hi <= A ->
    A <= P -> P + k <= A + n -> mapped m P k.
  Proof using .
    intros m A n P k (W0 & W1 & W) H1 H2 H3 x Hx. pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R.
    specialize (W (bv_unsigned x - A) ltac:(lia)). replace (A + (bv_unsigned x - A)) with (bv_unsigned x) in W by lia.
    rewrite DAUSImg.ref_wview_overlay in W by (rewrite Mem.wa_unsigned by lia; lia).
    rewrite <- (MState.Z_to_bv_bv_unsigned x). exact W.
  Qed.

End FXG.
