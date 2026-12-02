(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (      's cut): the BOTH walk of DUA/Zd/A_dcOk7F.v (template md5         ) against the laid
   both Both/DUA/Zd/A_dcOkStmt (b5's form) and A_dcStmt (ea0a42bd), on the both deflateCopy (both listing
   l.107347-       and the epilogue l.107002-      ). What the both code does differently: a 192-byte frame; the jump
   to the epilogue is to + 0xf0; adcA_okS has four more conjuncts. The three tree-descriptor stores and the 13
   restores are the template's, step for step. No head is re-stated; the lemma keeps the template's name; the step
   comments are the both code's. *)
(*        (zlib 1.4,           ; NEW): the walk of A_dcOkStmt.adcA_ok7, one of the seven cuts of deflateCopy's success
   piece (                 ; the code read is in                   ):
   the three dyn_tree pointers (NS + 2904 / 2928 / 2952 := NS + 212 / 2504 / 2748), the epilogue; return Z_OK.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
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
  try change (2 ^ 64) with 18446744073709551616 in KB; Z.div_mod_to_equations; lia.

Section Walk.
Context {rc : runConstT}.

Lemma adcA_ok7_ok : adcA_ok7.
Proof.
  unfold adcA_ok7.
  intros RNG F fc sp lo pv pd S NS Q m0 m za zf opq W P HH B c z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y3 y4 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    HS HM MUc WMc MI SZW NC PDC WR PR HR BR K.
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
  unfold A_DC_C6, DC_SIZE, adcA_frame in *.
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
  assert (FAM : Forall (fun r => adc_amem2 (fst r) (snd r)) [(NS, NS + 5968); (pd, pd + 112); (W, W + 2 * c_ws c); (P, P + 2 * c_ws c); (HH, HH + 2 * c_hs c); (B, B + 4 * c_lb c)])
    by (apply Forall_cons; [exact NM|]; apply Forall_cons; [exact PDM|]; apply Forall_cons; [exact WAM|]; apply Forall_cons; [exact PAM|]; apply Forall_cons; [exact HAM|]; apply Forall_cons; [exact BAM|]; apply Forall_nil).
  sh_atxH ESVN SVN NS (NS + 132) 16 FR0. sh_atxH ESVN SVN NS (NS + 5896) 737 FR0.
  sh_atxH ESVN SVN NS (NS + 80) 10 FR0. sh_atxH ESVN SVN NS (NS + 120) 15 FR0.
  pose proof (fr_cumA _ _ _ _ sp lo SVW FR0 MUc WMc eq_refl (proj2 SWS) LO ltac:(apply Forall_cons; [apx NA|]; apply Forall_cons; [apx PDA|]; apply Forall_cons; [apx WOF|]; apply Forall_cons; [apx POF|]; apply Forall_cons; [apx HOF|]; apply Forall_cons; [apx BOF|]; apply Forall_nil)) as FR.
  pose proof (stk_wmonoA _ _ _ _ ST0 LI WMc) as ST.
  pose proof (u8ro_cumA _ _ _ _ _ 746 sp SVW SZN0 MUc HN746 (proj1 SNB) (proj2 SNB) SPL SNW FAM) as SZN.
  apply dc_cells_split3 in NC. destruct NC as (NH & N7 & NMD & N11 & NTL).
  unfold dc_hdA in NH. unfold dc_midA in NMD. unfold dc_tlA in NTL.
  cbn [dc_set c_strm c_st c_b1 c_pb c_b2 c_po c_pn c_b3 c_ws c_b4 c_win c_b5 c_prv c_hd c_b6 c_hs c_b7 c_ss c_b8 c_ld
              c_b9 c_dd c_b10 c_bd c_b11 c_b12 c_sb c_lb c_sn c_b13 c_ins c_b14 c_hw c_sld c_b15] in NH, N7, NMD, N11, NTL.
  hide N7. hide N11.
  hide PDC.
  hide WR.  hide PR.  hide HR.  hide BR.
  unfold id in NA.
  pose proof NM as NMv. unfold amem_rng, HIGHMEM_LO, SHB in NMv.
  pose proof (munch_refl [(NS + 2904, NS + 2912); (NS + 2928, NS + 2936); (NS + 2952, NS + 2960)] m) as MUl. pose proof (wmono_refl psegs m) as WMl.
  (* + 0x654: srl a0,s2,3 ; add ; lbu shadow(NS + 2904) ; bnez ; add a1,s0,212 ; add a0,s2,24 ; sd a1 -> l_desc.dyn_tree *)
  zstep. zstep. sh_atx ESVN SVN NS (NS + 2904) 363. sh_rd SZN 363. zstep. zstep. if_false. zstep. zstep. zstep.
  (* srl a1,a0,3 ; add ; lbu shadow(NS + 2928) ; bnez ; add a0,s3,457 ; sd a0 -> d_desc.dyn_tree *)
  zstep. zstep. sh_atx ESVN SVN NS (NS + 2928) 366. sh_rd SZN 366. zstep. zstep. if_false. zstep. zstep.
  (* add a1,s2,48 ; srl ; add ; lbu shadow(NS + 2952) ; bnez ; add a2,s3,701 ; sd a2 -> bl_desc.dyn_tree ; j + 0xf0 *)
  zstep. zstep. zstep. sh_atx ESVN SVN NS (NS + 2952) 369. sh_rd SZN 369. zstep. zstep. if_false. zstep. zstep. zstep.
  (* the 13 restores ; add sp,192 ; ret *)
  do 14 zstep. release_frame FR ST sp. zstep.
  apply evtF_done.
  match goal with |- context [Z_to_bv 64 (?a + 192)] => replace (a + 192) with sp by lia end.
  unfold id in N7, N11.
  lazymatch goal with |- _ (MS _ _ _ _ _ ?M _) =>
    assert (N7' : rw_cells psegs M (NS + 176) [CB 2728 (c_b8 c)])
      by (eapply rw_CB_transportA; [exact N7| exact MUl| exact WMl|]; change (Z.of_nat 2728) with 2728;
          cbn [disjoint_from]; repeat split; try exact I; lia);
    assert (N11' : rw_cells psegs M (NS + 3008) [CB 2880 (c_b12 c)])
      by (eapply rw_CB_transportA; [exact N11| exact MUl| exact WMl|]; change (Z.of_nat 2880) with 2880;
          cbn [disjoint_from]; repeat split; try exact I; lia);
    assert (NCM : rw_cells psegs M NS (dc_cells (dc_set c pd B (B + (c_po c - c_pb c)) W P HH (NS + 212) (NS + 2504) (NS + 2748) (B + c_lb c))))
      by (apply dc_cells_split3; split; [exact NH|]; split; [exact N7'|]; split; [exact NMD|];
          split; [exact N11'| exact NTL]);
    assert (SZWM : stk_shz0 psegs M (sp - 192) 4096)
      by (unfold stk_shz0, shz0;
          rewrite (nshz_al (sp - 192 - 4096) 4096) by (clear - SP16 SPL; Z.div_mod_to_equations; lia);
          change (Z.to_nat (4096 / 8)) with 512%nat; unfold shadow_of, SHB; unfold id in ESVW; rewrite <- ESVW;
          exact SZW)
  end.
  pose proof (rt_cellsA_hiW _ _ _ RT0 MUc WMc ltac:(repeat constructor; cbn [fst]; lia)) as RTM.
  pose proof (rw_locA _ _ _ _ _ pd 112 PDC MUl WMl ltac:(lia) ltac:(szt) ltac:(apply Forall_cons; [apl NPD|]; apply Forall_cons; [apl NPD|]; apply Forall_cons; [apl NPD|]; apply Forall_nil)) as PDCM.
  pose proof (rw_locA _ _ _ _ _ W (2 * c_ws c) WR MUl WMl ltac:(lia) ltac:(szt) ltac:(apply Forall_cons; [apl AWN|]; apply Forall_cons; [apl AWN|]; apply Forall_cons; [apl AWN|]; apply Forall_nil)) as WRM.
  pose proof (rw_locA _ _ _ _ _ P (2 * c_ws c) PR MUl WMl ltac:(lia) ltac:(szt) ltac:(apply Forall_cons; [apl APN|]; apply Forall_cons; [apl APN|]; apply Forall_cons; [apl APN|]; apply Forall_nil)) as PRM.
  pose proof (rw_locA _ _ _ _ _ HH (2 * c_hs c) HR MUl WMl ltac:(lia) ltac:(szt) ltac:(apply Forall_cons; [apl AHN|]; apply Forall_cons; [apl AHN|]; apply Forall_cons; [apl AHN|]; apply Forall_nil)) as HRM.
  pose proof (rw_locA _ _ _ _ _ B (4 * c_lb c) BR MUl WMl ltac:(lia) ltac:(szt) ltac:(apply Forall_cons; [apl ABN|]; apply Forall_cons; [apl ABN|]; apply Forall_cons; [apl ABN|]; apply Forall_nil)) as BRM.
  eapply K; [exact MUc | exact WMc | exact MI | exact RTM | exact ST | exact SZWM | exact NCM | exact PDCM | exact WRM | exact PRM | exact HRM | exact BRM].
Qed.

End Walk.
