(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (      's cut): the BOTH walk of DUA/Zd/A_dcOk3F.v (template md5         ) against the laid
   both Both/DUA/Zd/A_dcOkStmt (b5's form) and A_dcStmt (ea0a42bd), on the both deflateCopy (both listing
   l.107205-      ). What the both code does differently: a 192-byte frame; the shadow of NS + 112 read through s11, P
   through s6, the shadow of NS + 80 from the slot 24 and NS + 80 from the slot 40; the count's in-range branch goes to
   + 0x4b4, where the both code checks (P | S->prev) & 1 (P2 / CP2 of adcA_okS) before the memcpy; adcA_okS has four
   more conjuncts. No head is re-stated; the lemma keeps the template's name; the step comments are the both code's. *)
(*        (zlib 1.4,           ; NEW): the walk of A_dcOkStmt.adcA_ok3, one of the seven cuts of deflateCopy's success
   piece (                 ; the code read is in                   ):
   memcpy(P, S->prev, 2 * adc_pn c) (the count's three ways: slid, strstart - insert out of range, in range);
   at its return + 0x490.
   The facts about the entry memory m0 (A_dcStmt.adcA_ok0) are carried across the cumulative munch when they are
   needed (A_dcKitF's rw_cumA / fr_cumA / u8ro_cumA / shz0_cumA); the apartness facts stay folded (adc_ap, adc_off,
   amem_rng) or hidden (id), so the stepper's lia never splits on them. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA.   (* rt_cellsA_munch *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dikitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcKit2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require Import A_dcCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcKitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcOkStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*           speed (     step 3, text-local     ), as the ASan twin *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

(* shadow(a) as the atom X + k (X = shadow(B), a in B's granule k): the address as written, else whichever shadow
   term of the goal lies in that granule *)
Local Ltac sh_atx E X B a k :=
  first
    [ lazymatch goal with |- context [Z.shiftr a 3 + 2147450880] => idtac end;
      replace (Z.shiftr a 3 + 2147450880) with (X + k)
        by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia])
    | match goal with |- context [Z.shiftr ?a' 3 + 2147450880] =>
        replace (Z.shiftr a' 3 + 2147450880) with (X + k)
          by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia])
      end ].
Local Ltac sh_atxH E X B a k H :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k) in H
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_back E X B a k :=
  try (replace (X + k) with (Z.shiftr a 3 + 2147450880)
         by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia])).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
Local Ltac hide H := let T := type of H in change (id T) in H.
(* an apartness fact as an element of a Forall: as it is, swapped, or by lia over it alone *)
Local Ltac apx H :=
  first [ exact H | exact (or_swA _ _ H)
        | (cbn [fst snd]; let T := fresh "T" in pose proof H as T;
           try unfold id in T; try unfold adc_ap in T; try unfold adc_off in T; clear - T; lia) ].
(* a goal by lia with one folded fact opened *)
Local Ltac apl H :=
  cbn [fst snd]; let T := fresh "T" in pose proof H as T;
  try unfold id in T; try unfold adc_ap in T; try unfold adc_off in T; lia.
(* a size bound of a cell list *)
Local Ltac szt :=
  try (rewrite dc_cells_sizeA; change (Z.of_nat 5968) with 5968); try unfold zs_cellsA; cbn [cells_size csize]; lia.
(* a register's value in the form the statement writes *)
Local Ltac znorm target :=
  try match goal with |- context [Z_to_bv 64 ?e] =>
        tryif constr_eq e target then fail else (replace e with target by ring)
      end.
(* an unsigned compare of two words read as integers *)
Local Ltac brtac KB :=
  rewrite ?unsigned_lit in KB by lia; rewrite ?unsigned_lit_wrap in KB;
  try (change 18446744073709551615 with (Z.ones 64) in KB; rewrite ?Z.land_ones in KB by lia);
  try change (2 ^ 64) with 18446744073709551616 in KB;
  (*           speed (   ), as the ASan twin: the branch goal never needs the alignment facts (`_ mod _ = 0`); their
     div/mod cost every call. Cleared by pattern, inside this goal only *)
  repeat match goal with H : _ mod _ = 0 |- _ => clear H end; Z.div_mod_to_equations; lia.

(** the slid word as `lw` loads it (sign-extended): zero iff its low 32 bits are *)
Lemma sx32_slidA : forall v, exists k,
  sx32 (Z_to_bv 64 v) = Z_to_bv 64 k /\ 0 <= k < 2^64 /\ (k = 0 <-> v mod 2^32 = 0).
Proof.
  intros v. exists (bv_unsigned (sx32 (Z_to_bv 64 v))).
  split; [symmetry; apply Z_to_bv_bv_unsigned|].
  split; [pose proof (bv_unsigned_in_range _ (sx32 (Z_to_bv 64 v))) as R; unfold bv_modulus in R;
          change (2 ^ Z.of_N 64) with (2^64) in R; lia|].
  unfold sx32. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296.
  change (Z.div 4294967296 2) with 2147483648. change (2 ^ 32) with 4294967296.
  assert (E : (v mod 18446744073709551616) mod 4294967296 = v mod 4294967296)
    by (symmetry; apply Znumtheory.Zmod_div_mod; [lia| lia| exists 4294967296; reflexivity]).
  pose proof (Z.mod_pos_bound v 18446744073709551616 ltac:(lia)) as RA.
  pose proof (Z.mod_pos_bound v 4294967296 ltac:(lia)) as RR.
  set (a := v mod 18446744073709551616) in *. set (r := v mod 4294967296) in *. clearbody a r.
  split; intros H; Z.div_mod_to_equations; lia.
Qed.

Section Walk.
Context {rc : runConstT}.
Hypothesis MCR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeR6a.asan_memcpy_run6aR.

Lemma adcA_ok3_ok : adcA_ok3.
Proof.
  unfold adcA_ok3.
  intros RNG F fc sp lo pv pd S NS Q m0 m za zf opq W P HH B c z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y3 y4 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    HS HM MUc WMc MI SZW NC PDC WR K.
  destruct HS as (GEO & SGEO & NGEO & SNS & FP & SFP & RG & BW & BP & BH & BB & RW & RP & RH & RB & RY & AP & QW & QP & QH & QB & QY
                  & P2 & H2 & CP2 & CH2).
  destruct HM as (ST0 & RT0 & FR0 & PVC0 & SZP0 & NWP0 & SZD0 & NWD0 & SC0 & SZS0 & SZN0 & XW0 & XP0 & XH0 & XB0 & XY0
                   & JW0 & JP0 & JH0 & JB0 & MW0 & MP0 & MH0 & MB0 & MY0).
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PPD & LI).
  destruct SGEO as (S0 & S8 & SM & SA & SI & SPV & SPD).
  destruct NGEO as (N0 & N8 & NM & NA & NI & NPV & NPD).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS & WPV & WPD).
  destruct SFP as (RS & RSS & RN & RNS & WS & WN).
  destruct RG as (WSR & HSR & LBR & SSR & INR & SNR & HWR & PNR & PBR & PEB & SYB).
  destruct BW as (WP0 & WAM & WOF & WIM). destruct BP as (PP0 & PAM & POF & PIM).
  destruct BH as (HP0 & HAM & HOF & HIM). destruct BB as (BP0 & BAM & BOF & BIM).
  destruct RW as (RW0 & RWAM & RWOF & RWRS & RWRD & RWWV).
  destruct RP as (RP0 & RPAM & RPOF & RPRS & RPRD & RPWV).
  destruct RH as (RH0 & RHAM & RHOF & RHRS & RHRD & RHWV).
  destruct RB as (RB0 & RBAM & RBOF & RBRS & RBRD & RBWV).
  destruct RY as (RY0 & RYAM & RYOF & RYRS & RYRD & RYWV).
  destruct AP as (AWN & AWD & AWS & APN & APD & APS & AHN & AHD & AHS & ABN & ABD & ABS & AWP & AWH & AWB & APH & APB
                  & AHB).
  destruct QW as (QWN & QWD & QWW & QWP & QWH & QWB).
  destruct QP as (QPN & QPD & QPW & QPP & QPH & QPB).
  destruct QH as (QHN & QHD & QHW & QHP & QHH & QHB).
  destruct QB as (QBN & QBD & QBW & QBP & QBH & QBB).
  destruct QY as (QYN & QYD & QYW & QYP & QYH & QYB).
  unfold A_DC_C2, A_DC_C3, DC_SIZE, adcA_frame in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
  unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST0 as [? _]; assumption).
  assert (NR : 0 < NS /\ NS + 5968 <= 2 ^ 47) by (clear - N0 NM; unfold amem_rng, HIGHMEM_LO, SHB in NM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; unfold amem_rng, HIGHMEM_LO, SHB in SM; lia).
  assert (PDR : 0 < pd /\ pd + 112 <= 2 ^ 47) by (clear - PD0 PDM; unfold amem_rng, HIGHMEM_LO, SHB in PDM; lia).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; unfold amem_rng, HIGHMEM_LO, SHB in PVM; lia).
  assert (WRG : 0 < W /\ W + 2 * c_ws c <= 2 ^ 47) by (clear - WP0 WAM; unfold amem_rng, HIGHMEM_LO, SHB in WAM; lia).
  assert (PRG : 0 < P /\ P + 2 * c_ws c <= 2 ^ 47) by (clear - PP0 PAM; unfold amem_rng, HIGHMEM_LO, SHB in PAM; lia).
  assert (HRG : 0 < HH /\ HH + 2 * c_hs c <= 2 ^ 47) by (clear - HP0 HAM; unfold amem_rng, HIGHMEM_LO, SHB in HAM; lia).
  assert (BRG : 0 < B /\ B + 4 * c_lb c <= 2 ^ 47) by (clear - BP0 BAM; unfold amem_rng, HIGHMEM_LO, SHB in BAM; lia).
  assert (RSTK' : rng RNG (sp - 192) 192) by (eapply rng_sub; [exact RSTK| lia| lia]).
  hide PVA. hide PDA. hide PPD. hide SA. hide SPV. hide SPD. hide NA. hide NPV. hide NPD. hide SNS.
  unfold stk_shz0, shz0 in SZW.
  rewrite (nshz_al (sp - 192 - 4096) 4096) in SZW by (clear - SP16 SPL; Z.div_mod_to_equations; lia).
  change (Z.to_nat (4096 / 8)) with 512%nat in SZW.
  unfold shz0 in SZS0, SZN0, SZD0.
  rewrite (nshz_al S 5968) in SZS0 by (clear - S8 S0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al NS 5968) in SZN0 by (clear - N8 N0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al pd 112) in SZD0 by (clear - PD8 PD0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS0, SZN0. change (Z.to_nat (112 / 8)) with 14%nat in SZD0.
  unfold shadow_of in SZW, SZS0, SZN0, SZD0, FR0, MUc, RSS, RNS, RPDS, K |- *.
  unfold SHB in SZW, SZS0, SZN0, SZD0, FR0, MUc, RSS, RNS, RPDS, K |- *.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  set (SVN := Z.shiftr NS 3 + 2147450880) in *.
  assert (ESVN : id (SVN = Z.shiftr NS 3 + 2147450880)) by reflexivity. clearbody SVN.
  set (SVD := Z.shiftr pd 3 + 2147450880) in *.
  assert (ESVD : id (SVD = Z.shiftr pd 3 + 2147450880)) by reflexivity. clearbody SVD.
  set (SVW := Z.shiftr (sp - 192 - 4096) 3 + 2147450880) in *.
  assert (ESVW : id (SVW = Z.shiftr (sp - 192 - 4096) 3 + 2147450880)) by reflexivity. clearbody SVW.
  assert (SSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS; clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SNB : 2147450880 <= SVN /\ SVN + 746 <= 17594333495296)
    by (unfold id in ESVN; rewrite ESVN; clear - NR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SDB : 2147450880 <= SVD /\ SVD + 14 <= 17594333495296)
    by (unfold id in ESVD; rewrite ESVD; clear - PDR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SWB : 2147450880 <= SVW /\ SVW + 512 <= 17594333495296)
    by (unfold id in ESVW; rewrite ESVW; clear - SP16 SPL SPH; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SWS : 0 <= SVW /\ SVW + 512 <= sp - 192) by (clear - SWB SPL; lia).
  assert (SSS : 0 <= SVS /\ SVS + 746 <= sp - 192) by (clear - SSB SPL; lia).
  assert (SNS' : 0 <= SVN /\ SVN + 746 <= sp - 192) by (clear - SNB SPL; lia).
  assert (SDS : 0 <= SVD /\ SVD + 14 <= sp - 192) by (clear - SDB SPL; lia).
  assert (HN512 : Z.of_nat (length (repeat (Z_to_bv 8 0) 512)) = 512) by (rewrite repeat_length; reflexivity).
  assert (HN746 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (NAS : id (NS + 5968 <= sp - 192 - 4096 \/ sp - 192 <= NS))
    by (unfold id in *; try unfold adc_off in NA; clear - NA LO; lia).
  assert (SAS : id (S + 5968 <= sp - 192 - 4096 \/ sp - 192 <= S))
    by (unfold id in *; try unfold adc_off in SA; clear - SA LO; lia).
  assert (PDAS : id (pd + 112 <= sp - 192 - 4096 \/ sp - 192 <= pd))
    by (unfold id in *; try unfold adc_off in PDA; clear - PDA LO; lia).
  assert (PVAS : id (pv + 112 <= sp - 192 - 4096 \/ sp - 192 <= pv))
    by (unfold id in *; try unfold adc_off in PVA; clear - PVA LO; lia).
  assert (WAS : id (W + 2 * c_ws c <= sp - 192 - 4096 \/ sp - 192 <= W))
    by (unfold id in *; try unfold adc_off in WOF; clear - WOF LO; lia).
  assert (PAS : id (P + 2 * c_ws c <= sp - 192 - 4096 \/ sp - 192 <= P))
    by (unfold id in *; try unfold adc_off in POF; clear - POF LO; lia).
  assert (HAS : id (HH + 2 * c_hs c <= sp - 192 - 4096 \/ sp - 192 <= HH))
    by (unfold id in *; try unfold adc_off in HOF; clear - HOF LO; lia).
  assert (BAS : id (B + 4 * c_lb c <= sp - 192 - 4096 \/ sp - 192 <= B))
    by (unfold id in *; try unfold adc_off in BOF; clear - BOF LO; lia).
  assert (SNW : id (SVN + 746 <= SVW \/ SVW + 512 <= SVN)).
  { unfold id in *. rewrite ESVN, ESVW. clear - NA N8 N0 SP16 LO LO0.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  assert (SSW : id (SVS + 746 <= SVW \/ SVW + 512 <= SVS)).
  { unfold id in *. rewrite ESVS, ESVW. clear - SA S8 S0 SP16 LO LO0.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  assert (SDW : id (SVD + 14 <= SVW \/ SVW + 512 <= SVD)).
  { unfold id in *. rewrite ESVD, ESVW. clear - PDA PD8 PD0 SP16 LO LO0.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  assert (FAM : Forall (fun r => adc_amem2 (fst r) (snd r)) [(NS, NS + 5968); (pd, pd + 112); (W, W + 2 * c_ws c)])
    by (apply Forall_cons; [exact NM|]; apply Forall_cons; [exact PDM|]; apply Forall_cons; [exact WAM|]; apply Forall_nil).
  sh_atxH ESVN SVN NS (NS + 132) 16 FR0. sh_atxH ESVN SVN NS (NS + 5896) 737 FR0.
  sh_atxH ESVN SVN NS (NS + 80) 10 FR0. sh_atxH ESVN SVN NS (NS + 120) 15 FR0.
  pose proof (fr_cumA _ _ _ _ sp lo SVW FR0 MUc WMc eq_refl (proj2 SWS) LO ltac:(apply Forall_cons; [apx NA|]; apply Forall_cons; [apx PDA|]; apply Forall_cons; [apx WOF|]; apply Forall_nil)) as FR.
  pose proof (stk_wmonoA _ _ _ _ ST0 LI WMc) as ST.
  pose proof (u8ro_cumA _ _ _ _ _ 746 sp SVW SZN0 MUc HN746 (proj1 SNB) (proj2 SNB) SPL SNW FAM) as SZN.
  pose proof (rw_cumA _ _ _ _ _ S 5968 lo sp SVW SC0 MUc WMc ltac:(lia) ltac:(szt) SM SA LO SWB
                ltac:(apply Forall_cons; [apx SNS|]; apply Forall_cons; [apx SPD|]; apply Forall_cons; [apx AWS|]; apply Forall_nil)) as SC.
  apply dc_cells_split3 in SC. destruct SC as (SH & _ & _ & _ & STL). unfold dc_hdA in SH. unfold dc_tlA in STL.
  pose proof (u8ro_cumA _ _ _ _ _ 746 sp SVW SZS0 MUc HN746 (proj1 SSB) (proj2 SSB) SPL SSW FAM) as SZS.
  apply dc_cells_split3 in NC. destruct NC as (NH & N7 & NMD & N11 & NTL).
  unfold dc_hdA in NH. unfold dc_midA in NMD. unfold dc_tlA in NTL.
  cbn [dc_set c_strm c_st c_b1 c_pb c_b2 c_po c_pn c_b3 c_ws c_b4 c_win c_b5 c_prv c_hd c_b6 c_hs c_b7 c_ss c_b8 c_ld
              c_b9 c_dd c_b10 c_bd c_b11 c_b12 c_sb c_lb c_sn c_b13 c_ins c_b14 c_hw c_sld c_b15] in NH, N7, NMD, N11, NTL.
  hide N7. hide N11.
  hide PDC.
  hide WR.
  pose proof (munch_refl [] m) as MUl. pose proof (wmono_refl psegs m) as WMl.
  assert (PNB : 0 <= adc_pn c <= c_ws c)
    by (unfold adc_pn; destruct (Z.eqb_spec (c_sld c mod 2 ^ 32) 0); destruct (Z.leb_spec 0 (c_ss c - c_ins c));
        destruct (Z.leb_spec (c_ss c - c_ins c) (c_ws c)); cbn [andb]; lia).
  unfold id in N7, N11.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M _) =>
    assert (N7' : rw_cells psegs M (NS + 176) [CB 2728 (c_b8 c)])
      by (eapply rw_CB_transportA; [exact N7| exact MUl| exact WMl|]; change (Z.of_nat 2728) with 2728;
          cbn [disjoint_from]; repeat split; try exact I; lia);
    assert (N11' : rw_cells psegs M (NS + 3008) [CB 2880 (c_b12 c)])
      by (eapply rw_CB_transportA; [exact N11| exact MUl| exact WMl|]; change (Z.of_nat 2880) with 2880;
          cbn [disjoint_from]; repeat split; try exact I; lia);
    assert (NCM : rw_cells psegs M NS (dc_cells (dc_set c pd B (c_po c) W P HH (c_ld c) (c_dd c) (c_bd c) (c_sb c))))
      by (apply dc_cells_split3; split; [exact NH|]; split; [exact N7'|]; split; [exact NMD|];
          split; [exact N11'| exact NTL]);
    assert (SZWM : stk_shz0 psegs M (sp - 192) 4096)
      by (unfold stk_shz0, shz0;
          rewrite (nshz_al (sp - 192 - 4096) 4096) by (clear - SP16 SPL; Z.div_mod_to_equations; lia);
          change (Z.to_nat (4096 / 8)) with 512%nat; unfold shadow_of, SHB; unfold id in ESVW; rewrite <- ESVW;
          exact SZW);
    assert (MAPM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped M (sp - 192 - 4096) 4096)
      by (eapply stk_mappedA; [exact ST| exact LI| lia| lia])
  end.
  pose proof (rt_cellsA_hiW _ _ _ RT0 MUc WMc ltac:(repeat constructor; cbn [fst]; lia)) as RTM.
  pose proof (rw_locA _ _ _ _ _ pd 112 PDC MUl WMl ltac:(lia) ltac:(szt) ltac:(apply Forall_nil)) as PDCM.
  pose proof (rw_locA _ _ _ _ _ W (2 * c_ws c) WR MUl WMl ltac:(lia) ltac:(szt) ltac:(apply Forall_nil)) as WRM.
  hide NCM. hide PDCM. hide WRM.
  (* both: the fact the inserted alignment check closes on (`(P | S->prev) & 1`), in the form the stepper leaves
     (      r63p: S->prev as read keeps its 64-bit mask) *)
  assert (PP1 : Z.land (Z.lor P (Z.land (c_prv c) 18446744073709551615)) 1 = 0).
  { rewrite Z.land_lor_distr_l, <- Z.land_assoc. change (Z.land 18446744073709551615 1) with 1.
    change 1 with (Z.ones 1). rewrite !Z.land_ones by lia. change (2 ^ 1) with 2.
    rewrite P2, CP2. reflexivity. }
  (* both: the shadows the registers hold, as atoms *)
  sh_atx ESVN SVN NS (NS + 96) 12. sh_atx ESVN SVN NS (NS + 16) 2. sh_atx ESVN SVN NS (NS + 112) 14.
  (* + 0x41c: lbu a0,0(s11) = shadow(NS + 112) ; bnez *)
  sh_rd SZN 14. zstep. zstep. if_false.
  (* add a0,s3,112 ; srl ; add ; lbu shadow(S + 112) ; ld a7,24(sp) = the shadow of NS + 80 ; bnez *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 112) 14. sh_rd SZS 14. zstep. zstep. zstep. if_false.
  (* ld a0,0(s6) = P ; add a2,s2,72 = S + 5960 ; srl ; add ; lb shadow(S + 5960) ; ld a1,112(s3) = S->prev ; bnez *)
  zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 5960) 745. sh_rd SZS 745. zstep. sx0. zstep. zstep. if_false.
  (* lw a2 = slid ; ld a6,40(sp) = NS + 80 ; bnez a2 (-> + 0x4a8) *)
  zstep. destruct (sx32_slidA (c_sld c)) as (sk & ESK & SKR & SK0). rewrite ESK. zstep. zstep.
  destruct (Z.eq_dec sk 0) as [SL0|SL0].
  - rewrite SL0. if_false.
    (* add a2,s3,172 ; srl ; add ; lb shadow(S + 172) ; bnez *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 172) 21. sh_rd SZS 21. zstep. sx0. zstep. if_false.
    (* add a3,s2,44 = S + 5932 ; srl ; add ; lb shadow(S + 5932) ; lw a2 = strstart ; bnez *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 5932) 741. sh_rd SZS 741. zstep. sx0.
    zstep. rewrite (Stdio_pure.sx32_small (c_ss c)) by lia. zstep. if_false.
    (* lb a4,0(a7) = shadow(NS + 80) ; lw a3 = insert ; bnez *)
    sh_rd SZN 10. zstep. sx0. zstep. rewrite (Stdio_pure.sx32_small (c_ins c)) by lia. zstep. if_false.
    (* lw a4,0(a6) = w_size ; subw a2,a2,a3 ; bgeu a4,a2 (-> + 0x4b4) *)
    zstep. rewrite (Stdio_pure.sx32_small (c_ws c)) by lia. zstep. rewrite A_dikitF.swrap_id32 by lia.
    znorm (c_ss c - c_ins c). zstep.
    destruct (Z_le_gt_dec 0 (c_ss c - c_ins c)) as [D0|D0];
      [destruct (Z_le_gt_dec (c_ss c - c_ins c) (c_ws c)) as [D1|D1]|].
    + (* 0 <= strstart - insert <= w_size: that many *)
      brF_t_by KB ltac:(brtac KB). clear KB.
      assert (EPN : adc_pn c = c_ss c - c_ins c)
        by (unfold adc_pn; destruct (Z.eqb_spec (c_sld c mod 2 ^ 32) 0); destruct (Z.leb_spec 0 (c_ss c - c_ins c));
            destruct (Z.leb_spec (c_ss c - c_ins c) (c_ws c)); cbn [andb]; lia).
      (* both + 0x4b4: or a3,a0,a1 ; and a3,a3,1 ; bnez a3 -> unimp ((P | S->prev) 2-aligned) *)
      zstep. zstep. zstep. brF_f KTa. clear KTa.
      (* sll a2,a2,32 ; srl a2,a2,31 (2 * the count) ; jal __asan_memcpy *)
      zstep. zstep.
      lazymatch goal with |- context [Z.shiftr (Z.land (Z.shiftl ?e 32) 18446744073709551615) 31] =>
        replace (Z.shiftr (Z.land (Z.shiftl e 32) 18446744073709551615) 31) with (2 * adc_pn c)
          by (symmetry; rewrite EPN; first [rewrite unsigned_lit by lia | idtac]; apply sl32_sr31A; lia)
      end.
      zstep.
      pose proof (rw_cumA _ _ _ _ _ (c_prv c) (2 * adc_pn c) lo sp SVW XP0 MUc WMc ltac:(lia) ltac:(szt) RPAM RPOF LO SWB
                    ltac:(apply Forall_cons; [apx QPN|]; apply Forall_cons; [apx QPD|]; apply Forall_cons; [apx QPW|]; apply Forall_nil)) as XS.
      pose proof (rw_cumA _ _ _ _ _ P (2 * c_ws c) lo sp SVW JP0 MUc WMc ltac:(lia) ltac:(szt) PAM POF LO SWB
                    ltac:(apply Forall_cons; [apx APN|]; apply Forall_cons; [apx APD|]; apply Forall_cons; [apx AWP|]; apply Forall_nil)) as XJ.
      pose proof (CB_sub0A _ _ _ _ (2 * adc_pn c) XJ ltac:(lia) ltac:(lia)) as XD.
      assert (RPRG : 0 < c_prv c /\ c_prv c + 2 * adc_pn c <= 2 ^ 47)
        by (pose proof RPAM as T; unfold amem_rng, HIGHMEM_LO, SHB in T; lia).
      assert (RPAS : id (c_prv c + 2 * adc_pn c <= sp - 192 - 4096 \/ sp - 192 <= c_prv c))
        by (unfold id in *; unfold adc_off in RPOF; clear - RPOF LO; lia).
      assert (DRAM : amem_rng (P) (2 * adc_pn c))
        by (pose proof PAM as T; unfold amem_rng, HIGHMEM_LO, SHB in T |- *; lia).
      assert (DRAS : id (P + 2 * adc_pn c <= sp - 192 - 4096 \/ sp - 192 <= P))
        by (pose proof PAS as T; unfold id in T |- *; lia).
      eapply (amcRD MCR RNG Q _ F fc) with (spc := sp - 192) (D := P) (Sr := c_prv c) (n := 2 * adc_pn c)
        (src := psrc) (junk := firstn (Z.to_nat (2 * adc_pn c)) jp);
        [ reflexivity | lia | lia | lia | lia | lia | lia
        | pose proof (SysStep.rw_cells_bytes_at _ _ _ _ XS) as BW_; cbn [cells_bytes cbytes] in BW_;
          rewrite app_nil_r in BW_; exact BW_
        | destruct XS as [[WF _] _]; cbn [cells_wf cell_wf] in WF; tauto
        | exact XD | apl QPP
        | intros NP; destruct (MP0 NP) as (Z1 & Z2 & W1 & W2);
          split; [apply shz0_shz; [lia| lia|
            exact (shz0_cumA _ _ _ _ _ sp SVW Z1 MUc ltac:(lia) NP RPAM ESVW SP16 SPL SPH RPAS FAM)]|];
          split; [apply shz0_shz; [lia| lia|
            exact (shz0_cumA _ _ _ _ _ sp SVW Z2 MUc ltac:(lia) NP DRAM ESVW SP16 SPL SPH DRAS FAM)]|];
          split; [exact (asan_win_wmono _ _ _ _ W1 WMc)| exact (asan_win_wmono _ _ _ _ W2 WMc)]
        | exact RTM | exact MI
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, HIGHMEM_LO; lia | lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; exact SZWM
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; exact MAPM
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; exact DRAS
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; exact RPAS
        | exact RIMG | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; eapply rng_sub; [exact RSTK| lia| lia]
        | exact RPRS | exact RPRD | exact RPWV
        | ].
      intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' mq DST1 MU1 WM1 SZW1 MI1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in MU1, SZW1.
      rewrite (nshz_al (sp - 192 - 4096) 4096) in MU1 by (clear - SP16 SPL; Z.div_mod_to_equations; lia).
      change (Z.of_nat (Z.to_nat (4096 / 8))) with 512 in MU1.
      unfold shadow_of, SHB in MU1. pose proof ESVW as EW. unfold id in EW. rewrite <- EW in MU1. clear EW.
      rewrite ret_pc_even by lia.
      pose proof (wmono_trans _ _ _ _ WMc WM1) as WMc1.
      pose proof (munch_stepA _ _ _ _ _ _ _ _ _ P (P + 2 * c_ws c)
                    (munch_snocA _ _ _ _ _ _ (P, P + 2 * c_ws c) MUc) MU1
                    ltac:(cbn [app In]; repeat first [left; reflexivity | right]) ltac:(lia) ltac:(lia)) as MUc1.
      cbn [app] in MUc1.
      pose proof (rw_mcR _ _ _ _ NS (5968) _ _ P (2 * c_ws c) _ _ _ NCM MU1 WM1 ltac:(lia) ltac:(szt) ltac:(lia) ltac:(lia)
                    NM ltac:(apx APN) NAS SWB) as NC1.
      pose proof (rw_mcR _ _ _ _ pd (112) _ _ P (2 * c_ws c) _ _ _ PDCM MU1 WM1 ltac:(lia) ltac:(szt) ltac:(lia) ltac:(lia)
                    PDM ltac:(apx APD) PDAS SWB) as PDC1.
      pose proof (rw_mcR _ _ _ _ W (2 * c_ws c) _ _ P (2 * c_ws c) _ _ _ WRM MU1 WM1 ltac:(lia) ltac:(szt) ltac:(lia) ltac:(lia)
                    WAM ltac:(apx AWP) WAS SWB) as WR1.
      pose proof (CB_blit0A _ _ _ _ _ (2 * adc_pn c) _ (2 * c_ws c) _ _ _ XJ MU1 WM1 DST1 ltac:(lia) ltac:(lia) ltac:(lia)
                    PAM PAS SWB) as PR1.
      sh_back ESVN SVN NS (NS + 96) 12. sh_back ESVN SVN NS (NS + 16) 2. sh_back ESVN SVN NS (NS + 112) 14.
      eapply K; [exact MUc1 | exact WMc1 | exact MI1 | exact SZW1 | exact NC1 | exact PDC1 | exact WR1 | exact PR1].
    + (* strstart - insert above w_size: w_size *)
      brF_f_by KB ltac:(brtac KB). clear KB.
      (* + 0x4a8: lb a2,0(a7) = shadow(NS + 80) ; bnez ; lw a2,0(a6) = w_size *)
      sh_rd SZN 10. zstep. sx0. zstep. if_false. zstep. rewrite (Stdio_pure.sx32_small (c_ws c)) by lia.
      assert (EPN : adc_pn c = c_ws c)
        by (unfold adc_pn; destruct (Z.eqb_spec (c_sld c mod 2 ^ 32) 0); destruct (Z.leb_spec 0 (c_ss c - c_ins c));
            destruct (Z.leb_spec (c_ss c - c_ins c) (c_ws c)); cbn [andb]; lia).
      (* both + 0x4b4: or a3,a0,a1 ; and a3,a3,1 ; bnez a3 -> unimp ((P | S->prev) 2-aligned) *)
      zstep. zstep. zstep. brF_f KTa. clear KTa.
      (* sll a2,a2,32 ; srl a2,a2,31 (2 * the count) ; jal __asan_memcpy *)
      zstep. zstep.
      lazymatch goal with |- context [Z.shiftr (Z.land (Z.shiftl ?e 32) 18446744073709551615) 31] =>
        replace (Z.shiftr (Z.land (Z.shiftl e 32) 18446744073709551615) 31) with (2 * adc_pn c)
          by (symmetry; rewrite EPN; first [rewrite unsigned_lit by lia | idtac]; apply sl32_sr31A; lia)
      end.
      zstep.
      pose proof (rw_cumA _ _ _ _ _ (c_prv c) (2 * adc_pn c) lo sp SVW XP0 MUc WMc ltac:(lia) ltac:(szt) RPAM RPOF LO SWB
                    ltac:(apply Forall_cons; [apx QPN|]; apply Forall_cons; [apx QPD|]; apply Forall_cons; [apx QPW|]; apply Forall_nil)) as XS.
      pose proof (rw_cumA _ _ _ _ _ P (2 * c_ws c) lo sp SVW JP0 MUc WMc ltac:(lia) ltac:(szt) PAM POF LO SWB
                    ltac:(apply Forall_cons; [apx APN|]; apply Forall_cons; [apx APD|]; apply Forall_cons; [apx AWP|]; apply Forall_nil)) as XJ.
      pose proof (CB_sub0A _ _ _ _ (2 * adc_pn c) XJ ltac:(lia) ltac:(lia)) as XD.
      assert (RPRG : 0 < c_prv c /\ c_prv c + 2 * adc_pn c <= 2 ^ 47)
        by (pose proof RPAM as T; unfold amem_rng, HIGHMEM_LO, SHB in T; lia).
      assert (RPAS : id (c_prv c + 2 * adc_pn c <= sp - 192 - 4096 \/ sp - 192 <= c_prv c))
        by (unfold id in *; unfold adc_off in RPOF; clear - RPOF LO; lia).
      assert (DRAM : amem_rng (P) (2 * adc_pn c))
        by (pose proof PAM as T; unfold amem_rng, HIGHMEM_LO, SHB in T |- *; lia).
      assert (DRAS : id (P + 2 * adc_pn c <= sp - 192 - 4096 \/ sp - 192 <= P))
        by (pose proof PAS as T; unfold id in T |- *; lia).
      eapply (amcRD MCR RNG Q _ F fc) with (spc := sp - 192) (D := P) (Sr := c_prv c) (n := 2 * adc_pn c)
        (src := psrc) (junk := firstn (Z.to_nat (2 * adc_pn c)) jp);
        [ reflexivity | lia | lia | lia | lia | lia | lia
        | pose proof (SysStep.rw_cells_bytes_at _ _ _ _ XS) as BW_; cbn [cells_bytes cbytes] in BW_;
          rewrite app_nil_r in BW_; exact BW_
        | destruct XS as [[WF _] _]; cbn [cells_wf cell_wf] in WF; tauto
        | exact XD | apl QPP
        | intros NP; destruct (MP0 NP) as (Z1 & Z2 & W1 & W2);
          split; [apply shz0_shz; [lia| lia|
            exact (shz0_cumA _ _ _ _ _ sp SVW Z1 MUc ltac:(lia) NP RPAM ESVW SP16 SPL SPH RPAS FAM)]|];
          split; [apply shz0_shz; [lia| lia|
            exact (shz0_cumA _ _ _ _ _ sp SVW Z2 MUc ltac:(lia) NP DRAM ESVW SP16 SPL SPH DRAS FAM)]|];
          split; [exact (asan_win_wmono _ _ _ _ W1 WMc)| exact (asan_win_wmono _ _ _ _ W2 WMc)]
        | exact RTM | exact MI
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, HIGHMEM_LO; lia | lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; exact SZWM
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; exact MAPM
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; exact DRAS
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; exact RPAS
        | exact RIMG | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; eapply rng_sub; [exact RSTK| lia| lia]
        | exact RPRS | exact RPRD | exact RPWV
        | ].
      intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' mq DST1 MU1 WM1 SZW1 MI1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in MU1, SZW1.
      rewrite (nshz_al (sp - 192 - 4096) 4096) in MU1 by (clear - SP16 SPL; Z.div_mod_to_equations; lia).
      change (Z.of_nat (Z.to_nat (4096 / 8))) with 512 in MU1.
      unfold shadow_of, SHB in MU1. pose proof ESVW as EW. unfold id in EW. rewrite <- EW in MU1. clear EW.
      rewrite ret_pc_even by lia.
      pose proof (wmono_trans _ _ _ _ WMc WM1) as WMc1.
      pose proof (munch_stepA _ _ _ _ _ _ _ _ _ P (P + 2 * c_ws c)
                    (munch_snocA _ _ _ _ _ _ (P, P + 2 * c_ws c) MUc) MU1
                    ltac:(cbn [app In]; repeat first [left; reflexivity | right]) ltac:(lia) ltac:(lia)) as MUc1.
      cbn [app] in MUc1.
      pose proof (rw_mcR _ _ _ _ NS (5968) _ _ P (2 * c_ws c) _ _ _ NCM MU1 WM1 ltac:(lia) ltac:(szt) ltac:(lia) ltac:(lia)
                    NM ltac:(apx APN) NAS SWB) as NC1.
      pose proof (rw_mcR _ _ _ _ pd (112) _ _ P (2 * c_ws c) _ _ _ PDCM MU1 WM1 ltac:(lia) ltac:(szt) ltac:(lia) ltac:(lia)
                    PDM ltac:(apx APD) PDAS SWB) as PDC1.
      pose proof (rw_mcR _ _ _ _ W (2 * c_ws c) _ _ P (2 * c_ws c) _ _ _ WRM MU1 WM1 ltac:(lia) ltac:(szt) ltac:(lia) ltac:(lia)
                    WAM ltac:(apx AWP) WAS SWB) as WR1.
      pose proof (CB_blit0A _ _ _ _ _ (2 * adc_pn c) _ (2 * c_ws c) _ _ _ XJ MU1 WM1 DST1 ltac:(lia) ltac:(lia) ltac:(lia)
                    PAM PAS SWB) as PR1.
      sh_back ESVN SVN NS (NS + 96) 12. sh_back ESVN SVN NS (NS + 16) 2. sh_back ESVN SVN NS (NS + 112) 14.
      eapply K; [exact MUc1 | exact WMc1 | exact MI1 | exact SZW1 | exact NC1 | exact PDC1 | exact WR1 | exact PR1].
    + (* strstart - insert negative: w_size *)
      brF_f_by KB ltac:(brtac KB). clear KB.
      (* + 0x4a8: lb a2,0(a7) = shadow(NS + 80) ; bnez ; lw a2,0(a6) = w_size *)
      sh_rd SZN 10. zstep. sx0. zstep. if_false. zstep. rewrite (Stdio_pure.sx32_small (c_ws c)) by lia.
      assert (EPN : adc_pn c = c_ws c)
        by (unfold adc_pn; destruct (Z.eqb_spec (c_sld c mod 2 ^ 32) 0); destruct (Z.leb_spec 0 (c_ss c - c_ins c));
            destruct (Z.leb_spec (c_ss c - c_ins c) (c_ws c)); cbn [andb]; lia).
      (* both + 0x4b4: or a3,a0,a1 ; and a3,a3,1 ; bnez a3 -> unimp ((P | S->prev) 2-aligned) *)
      zstep. zstep. zstep. brF_f KTa. clear KTa.
      (* sll a2,a2,32 ; srl a2,a2,31 (2 * the count) ; jal __asan_memcpy *)
      zstep. zstep.
      lazymatch goal with |- context [Z.shiftr (Z.land (Z.shiftl ?e 32) 18446744073709551615) 31] =>
        replace (Z.shiftr (Z.land (Z.shiftl e 32) 18446744073709551615) 31) with (2 * adc_pn c)
          by (symmetry; rewrite EPN; first [rewrite unsigned_lit by lia | idtac]; apply sl32_sr31A; lia)
      end.
      zstep.
      pose proof (rw_cumA _ _ _ _ _ (c_prv c) (2 * adc_pn c) lo sp SVW XP0 MUc WMc ltac:(lia) ltac:(szt) RPAM RPOF LO SWB
                    ltac:(apply Forall_cons; [apx QPN|]; apply Forall_cons; [apx QPD|]; apply Forall_cons; [apx QPW|]; apply Forall_nil)) as XS.
      pose proof (rw_cumA _ _ _ _ _ P (2 * c_ws c) lo sp SVW JP0 MUc WMc ltac:(lia) ltac:(szt) PAM POF LO SWB
                    ltac:(apply Forall_cons; [apx APN|]; apply Forall_cons; [apx APD|]; apply Forall_cons; [apx AWP|]; apply Forall_nil)) as XJ.
      pose proof (CB_sub0A _ _ _ _ (2 * adc_pn c) XJ ltac:(lia) ltac:(lia)) as XD.
      assert (RPRG : 0 < c_prv c /\ c_prv c + 2 * adc_pn c <= 2 ^ 47)
        by (pose proof RPAM as T; unfold amem_rng, HIGHMEM_LO, SHB in T; lia).
      assert (RPAS : id (c_prv c + 2 * adc_pn c <= sp - 192 - 4096 \/ sp - 192 <= c_prv c))
        by (unfold id in *; unfold adc_off in RPOF; clear - RPOF LO; lia).
      assert (DRAM : amem_rng (P) (2 * adc_pn c))
        by (pose proof PAM as T; unfold amem_rng, HIGHMEM_LO, SHB in T |- *; lia).
      assert (DRAS : id (P + 2 * adc_pn c <= sp - 192 - 4096 \/ sp - 192 <= P))
        by (pose proof PAS as T; unfold id in T |- *; lia).
      eapply (amcRD MCR RNG Q _ F fc) with (spc := sp - 192) (D := P) (Sr := c_prv c) (n := 2 * adc_pn c)
        (src := psrc) (junk := firstn (Z.to_nat (2 * adc_pn c)) jp);
        [ reflexivity | lia | lia | lia | lia | lia | lia
        | pose proof (SysStep.rw_cells_bytes_at _ _ _ _ XS) as BW_; cbn [cells_bytes cbytes] in BW_;
          rewrite app_nil_r in BW_; exact BW_
        | destruct XS as [[WF _] _]; cbn [cells_wf cell_wf] in WF; tauto
        | exact XD | apl QPP
        | intros NP; destruct (MP0 NP) as (Z1 & Z2 & W1 & W2);
          split; [apply shz0_shz; [lia| lia|
            exact (shz0_cumA _ _ _ _ _ sp SVW Z1 MUc ltac:(lia) NP RPAM ESVW SP16 SPL SPH RPAS FAM)]|];
          split; [apply shz0_shz; [lia| lia|
            exact (shz0_cumA _ _ _ _ _ sp SVW Z2 MUc ltac:(lia) NP DRAM ESVW SP16 SPL SPH DRAS FAM)]|];
          split; [exact (asan_win_wmono _ _ _ _ W1 WMc)| exact (asan_win_wmono _ _ _ _ W2 WMc)]
        | exact RTM | exact MI
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, HIGHMEM_LO; lia | lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; exact SZWM
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; exact MAPM
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; exact DRAS
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; exact RPAS
        | exact RIMG | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; eapply rng_sub; [exact RSTK| lia| lia]
        | exact RPRS | exact RPRD | exact RPWV
        | ].
      intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' mq DST1 MU1 WM1 SZW1 MI1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in MU1, SZW1.
      rewrite (nshz_al (sp - 192 - 4096) 4096) in MU1 by (clear - SP16 SPL; Z.div_mod_to_equations; lia).
      change (Z.of_nat (Z.to_nat (4096 / 8))) with 512 in MU1.
      unfold shadow_of, SHB in MU1. pose proof ESVW as EW. unfold id in EW. rewrite <- EW in MU1. clear EW.
      rewrite ret_pc_even by lia.
      pose proof (wmono_trans _ _ _ _ WMc WM1) as WMc1.
      pose proof (munch_stepA _ _ _ _ _ _ _ _ _ P (P + 2 * c_ws c)
                    (munch_snocA _ _ _ _ _ _ (P, P + 2 * c_ws c) MUc) MU1
                    ltac:(cbn [app In]; repeat first [left; reflexivity | right]) ltac:(lia) ltac:(lia)) as MUc1.
      cbn [app] in MUc1.
      pose proof (rw_mcR _ _ _ _ NS (5968) _ _ P (2 * c_ws c) _ _ _ NCM MU1 WM1 ltac:(lia) ltac:(szt) ltac:(lia) ltac:(lia)
                    NM ltac:(apx APN) NAS SWB) as NC1.
      pose proof (rw_mcR _ _ _ _ pd (112) _ _ P (2 * c_ws c) _ _ _ PDCM MU1 WM1 ltac:(lia) ltac:(szt) ltac:(lia) ltac:(lia)
                    PDM ltac:(apx APD) PDAS SWB) as PDC1.
      pose proof (rw_mcR _ _ _ _ W (2 * c_ws c) _ _ P (2 * c_ws c) _ _ _ WRM MU1 WM1 ltac:(lia) ltac:(szt) ltac:(lia) ltac:(lia)
                    WAM ltac:(apx AWP) WAS SWB) as WR1.
      pose proof (CB_blit0A _ _ _ _ _ (2 * adc_pn c) _ (2 * c_ws c) _ _ _ XJ MU1 WM1 DST1 ltac:(lia) ltac:(lia) ltac:(lia)
                    PAM PAS SWB) as PR1.
      sh_back ESVN SVN NS (NS + 96) 12. sh_back ESVN SVN NS (NS + 16) 2. sh_back ESVN SVN NS (NS + 112) 14.
      eapply K; [exact MUc1 | exact WMc1 | exact MI1 | exact SZW1 | exact NC1 | exact PDC1 | exact WR1 | exact PR1].
  - (* the source has slid: w_size *)
    brF_t KS. clear KS.
    (* + 0x4a8: lb a2,0(a7) = shadow(NS + 80) ; bnez ; lw a2,0(a6) = w_size *)
    sh_rd SZN 10. zstep. sx0. zstep. if_false. zstep. rewrite (Stdio_pure.sx32_small (c_ws c)) by lia.
    assert (EPN : adc_pn c = c_ws c)
      by (unfold adc_pn; destruct (Z.eqb_spec (c_sld c mod 2 ^ 32) 0); destruct (Z.leb_spec 0 (c_ss c - c_ins c));
          destruct (Z.leb_spec (c_ss c - c_ins c) (c_ws c)); cbn [andb]; lia).
    (* both + 0x4b4: or a3,a0,a1 ; and a3,a3,1 ; bnez a3 -> unimp ((P | S->prev) 2-aligned) *)
    zstep. zstep. zstep. brF_f KTa. clear KTa.
    (* sll a2,a2,32 ; srl a2,a2,31 (2 * the count) ; jal __asan_memcpy *)
    zstep. zstep.
    lazymatch goal with |- context [Z.shiftr (Z.land (Z.shiftl ?e 32) 18446744073709551615) 31] =>
      replace (Z.shiftr (Z.land (Z.shiftl e 32) 18446744073709551615) 31) with (2 * adc_pn c)
        by (symmetry; rewrite EPN; first [rewrite unsigned_lit by lia | idtac]; apply sl32_sr31A; lia)
    end.
    zstep.
    pose proof (rw_cumA _ _ _ _ _ (c_prv c) (2 * adc_pn c) lo sp SVW XP0 MUc WMc ltac:(lia) ltac:(szt) RPAM RPOF LO SWB
                  ltac:(apply Forall_cons; [apx QPN|]; apply Forall_cons; [apx QPD|]; apply Forall_cons; [apx QPW|]; apply Forall_nil)) as XS.
    pose proof (rw_cumA _ _ _ _ _ P (2 * c_ws c) lo sp SVW JP0 MUc WMc ltac:(lia) ltac:(szt) PAM POF LO SWB
                  ltac:(apply Forall_cons; [apx APN|]; apply Forall_cons; [apx APD|]; apply Forall_cons; [apx AWP|]; apply Forall_nil)) as XJ.
    pose proof (CB_sub0A _ _ _ _ (2 * adc_pn c) XJ ltac:(lia) ltac:(lia)) as XD.
    assert (RPRG : 0 < c_prv c /\ c_prv c + 2 * adc_pn c <= 2 ^ 47)
      by (pose proof RPAM as T; unfold amem_rng, HIGHMEM_LO, SHB in T; lia).
    assert (RPAS : id (c_prv c + 2 * adc_pn c <= sp - 192 - 4096 \/ sp - 192 <= c_prv c))
      by (unfold id in *; unfold adc_off in RPOF; clear - RPOF LO; lia).
    assert (DRAM : amem_rng (P) (2 * adc_pn c))
      by (pose proof PAM as T; unfold amem_rng, HIGHMEM_LO, SHB in T |- *; lia).
    assert (DRAS : id (P + 2 * adc_pn c <= sp - 192 - 4096 \/ sp - 192 <= P))
      by (pose proof PAS as T; unfold id in T |- *; lia).
    eapply (amcRD MCR RNG Q _ F fc) with (spc := sp - 192) (D := P) (Sr := c_prv c) (n := 2 * adc_pn c)
      (src := psrc) (junk := firstn (Z.to_nat (2 * adc_pn c)) jp);
      [ reflexivity | lia | lia | lia | lia | lia | lia
      | pose proof (SysStep.rw_cells_bytes_at _ _ _ _ XS) as BW_; cbn [cells_bytes cbytes] in BW_;
        rewrite app_nil_r in BW_; exact BW_
      | destruct XS as [[WF _] _]; cbn [cells_wf cell_wf] in WF; tauto
      | exact XD | apl QPP
      | intros NP; destruct (MP0 NP) as (Z1 & Z2 & W1 & W2);
        split; [apply shz0_shz; [lia| lia|
          exact (shz0_cumA _ _ _ _ _ sp SVW Z1 MUc ltac:(lia) NP RPAM ESVW SP16 SPL SPH RPAS FAM)]|];
        split; [apply shz0_shz; [lia| lia|
          exact (shz0_cumA _ _ _ _ _ sp SVW Z2 MUc ltac:(lia) NP DRAM ESVW SP16 SPL SPH DRAS FAM)]|];
        split; [exact (asan_win_wmono _ _ _ _ W1 WMc)| exact (asan_win_wmono _ _ _ _ W2 WMc)]
      | exact RTM | exact MI
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, HIGHMEM_LO; lia | lia
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; exact SZWM
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; exact MAPM
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; exact DRAS
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; exact RPAS
      | exact RIMG | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; eapply rng_sub; [exact RSTK| lia| lia]
      | exact RPRS | exact RPRD | exact RPWV
      | ].
    intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' mq DST1 MU1 WM1 SZW1 MI1.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in MU1, SZW1.
    rewrite (nshz_al (sp - 192 - 4096) 4096) in MU1 by (clear - SP16 SPL; Z.div_mod_to_equations; lia).
    change (Z.of_nat (Z.to_nat (4096 / 8))) with 512 in MU1.
    unfold shadow_of, SHB in MU1. pose proof ESVW as EW. unfold id in EW. rewrite <- EW in MU1. clear EW.
    rewrite ret_pc_even by lia.
    pose proof (wmono_trans _ _ _ _ WMc WM1) as WMc1.
    pose proof (munch_stepA _ _ _ _ _ _ _ _ _ P (P + 2 * c_ws c)
                  (munch_snocA _ _ _ _ _ _ (P, P + 2 * c_ws c) MUc) MU1
                  ltac:(cbn [app In]; repeat first [left; reflexivity | right]) ltac:(lia) ltac:(lia)) as MUc1.
    cbn [app] in MUc1.
    pose proof (rw_mcR _ _ _ _ NS (5968) _ _ P (2 * c_ws c) _ _ _ NCM MU1 WM1 ltac:(lia) ltac:(szt) ltac:(lia) ltac:(lia)
                  NM ltac:(apx APN) NAS SWB) as NC1.
    pose proof (rw_mcR _ _ _ _ pd (112) _ _ P (2 * c_ws c) _ _ _ PDCM MU1 WM1 ltac:(lia) ltac:(szt) ltac:(lia) ltac:(lia)
                  PDM ltac:(apx APD) PDAS SWB) as PDC1.
    pose proof (rw_mcR _ _ _ _ W (2 * c_ws c) _ _ P (2 * c_ws c) _ _ _ WRM MU1 WM1 ltac:(lia) ltac:(szt) ltac:(lia) ltac:(lia)
                  WAM ltac:(apx AWP) WAS SWB) as WR1.
    pose proof (CB_blit0A _ _ _ _ _ (2 * adc_pn c) _ (2 * c_ws c) _ _ _ XJ MU1 WM1 DST1 ltac:(lia) ltac:(lia) ltac:(lia)
                  PAM PAS SWB) as PR1.
    sh_back ESVN SVN NS (NS + 96) 12. sh_back ESVN SVN NS (NS + 16) 2. sh_back ESVN SVN NS (NS + 112) 14.
    eapply K; [exact MUc1 | exact WMc1 | exact MI1 | exact SZW1 | exact NC1 | exact PDC1 | exact WR1 | exact PR1].
Qed.

End Walk.
