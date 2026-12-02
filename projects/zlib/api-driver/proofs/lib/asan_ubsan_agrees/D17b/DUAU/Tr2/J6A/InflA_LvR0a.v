(*                             (file mtime): image size respelled to the     form `(AddrAU.img_hi - AddrAU.img_lo)` (                         ;
   as          's p1d InflCtx6a), was the addr! form (                        ). *)
(*     (                              ): the 11-15 decimal address literals named in          's ASan r2 forms (          p1r44 /
   p1shbfix rules): image range img_lo / img_hi, the static tables' shadow offsets; values (u16 bounds, mode numbers) kept. *)
(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b2 (                ), seat of             ,             the both image's edition of                   (ASan text md5                                 ): its Require lines and qualified names point at Both/, and the numbers of its rules are re-ported (            has every changed line,              every number in the image's range). Comments below are the ASan text's and may name ASan numbers. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LvR0a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 (g-residue,           ): the facts every leave / whole-call step takes from ictxA and IAFP,
(* reloc_lits: moved to the unpatched link (         ) *)
(* reloc_lits: moved to the unpatched link (        ) *)
   in the forms the walks state them (InflA_En7a derived them inline; the G6 files share them from here):
   - ia_fp_facts: the footprint of the frame, the z_stream, the state, hbuf's frame, the callees' stack, the image, and
     of the z_stream's, the state's and hbuf's shadow (as the walks place shadow bytes, P / 2 ^ 3 + SHB);
   - ia_sep_facts: the frame, the z_stream, the state and hbuf's frame pairwise apart, and the frame's layout bounds. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! (              ) *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Facts.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

  Lemma ia_fp_facts : forall RNG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA (sp - FA) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ZP 112 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG NF 64 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (CSP - 16384) 16384
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (NF / 2 ^ 3 + 2147450880) 8.
  Proof.
    intros RNG C FP.
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    pose proof (fa_obj v RNG FP) as FO.
    split; [apply FO; left; reflexivity|].
    split; [apply FO; right; right; left; reflexivity|].
    split; [apply FO; right; right; right; left; reflexivity|].
    split; [apply FO; right; left; reflexivity|].
    split; [apply FO; right; right; right; right; left; reflexivity|].
    split; [exact (fa_img v RNG FP)|].
    split.
    { pose proof (sh_rng_div RNG ZP 112 (fa_sh v RNG FP ZP 112
                    (or_introl (or_intror (or_intror (or_introl eq_refl)))))) as H. unfold shlo, shln in H.
      replace ((ZP + 112 - 1) / 2 ^ 3 - ZP / 2 ^ 3 + 1) with 14 in H; [exact H|].
      clear - CZ3. Z.div_mod_to_equations. lia. }
    split.
    { pose proof (sh_rng_div RNG S 7176 (fa_sh v RNG FP S 7176
                    (or_introl (or_intror (or_intror (or_intror (or_introl eq_refl))))))) as H. unfold shlo, shln in H.
      replace ((S + 7176 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1) with 897 in H; [exact H|].
      clear - CS3. Z.div_mod_to_equations. lia. }
    { pose proof (sh_rng_div RNG NF IA_NFR (fa_sh v RNG FP NF IA_NFR (or_introl (or_intror (or_introl eq_refl)))))
        as H. unfold shlo, shln, IA_NFR in H.
      replace ((NF + 64 - 1) / 2 ^ 3 - NF / 2 ^ 3 + 1) with 8 in H; [exact H|].
      clear - CN3. Z.div_mod_to_equations. lia. }
  Qed.

  Lemma ia_sep_facts : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v ->
    (ZP + 112 <= FA \/ sp <= ZP) /\ (S + 7176 <= FA \/ sp <= S) /\ (ZP + 112 <= S \/ S + 7176 <= ZP)
    /\ (NF + 64 <= FA \/ sp <= NF) /\ (NF + 64 <= ZP \/ ZP + 112 <= NF) /\ (NF + 64 <= S \/ S + 7176 <= NF)
    /\ sp - 703 <= FA <= sp - 672 /\ FA mod 32 = 0 /\ 2 ^ 20 <= FA /\ sp <= 2 ^ 47
    /\ 0 < ZP /\ ZP + 112 <= 2 ^ 47 /\ ZP mod 8 = 0 /\ 0 < S /\ S + 7176 <= 2 ^ 47 /\ S mod 16 = 0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA (sp - FA).
  Proof.
    intros C.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3). pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE, IA_NFR in *.
    pose proof (apart_of_forall ZP 112 FA sp ltac:(lia) ltac:(lia)
                  (fun x Hx => proj1 (proj2 (ia_d_sZ v C x Hx)))) as DZF.
    pose proof (apart_of_forall S 7176 FA sp ltac:(lia) ltac:(lia)
                  (fun x Hx => proj1 (proj2 (ia_d_sS v C x Hx)))) as DSF.
    pose proof (ia_d_ZS v C) as DZS. unfold sep in DZS.
    pose proof (ia_d_fN v C) as DNF. unfold IA_NFR in DNF.
    pose proof (apart_of_forall ZP 112 NF (NF + 64) ltac:(lia) ltac:(lia)
                  (fun x Hx => proj2 (proj2 (ia_d_sZ v C x Hx)))) as DNZ.
    pose proof (apart_of_forall S 7176 NF (NF + 64) ltac:(lia) ltac:(lia)
                  (fun x Hx => proj2 (proj2 (ia_d_sS v C x Hx)))) as DNS.
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    split; [exact DZF|]. split; [exact DSF|]. split; [exact DZS|]. split; [exact DNF|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Fa2|]. split; [lia|]. split; [lia|].
    split; [lia|]. split; [exact Z47|]. split; [exact CZ3|]. split; [lia|]. split; [exact S47|].
    split; [exact CS3 | exact Am_F].
  Qed.
End Facts.
End FXG.
